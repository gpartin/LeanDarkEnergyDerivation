import LeanDarkEnergy.PulseWorld

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

/- E and the forward magnetic difference in transverse complex coordinates.
The quarter-turn of the magnetic basis and the common 1/dt are absorbed
into the units. The effective source is entirely native. -/
def E (P : Block) (i : ℤ) := P.2.z i - P.1.z i
def M (P : Block) (i : ℤ) := P.2.z i - P.2.z (i+1)
def source (P : Block) (i : ℤ) :=
  (dt:ℂ)^2 * (-(loadTerm (fields P.2) i:ℂ)*P.2.z i +
      strength*bond (det P.2) i*star (P.2.a i))
def Maxwell (P : Block) (i : ℤ) :=
  E (step P) i = E P i + M P (i-1) - M P i + source P i ∧
  M (step P) i = M P i + E (step P) i - E (step P) (i+1)

theorem curl (P : Block) (i : ℤ) : Maxwell P i := by
  simp only [Maxwell,E,M,source,step,next,advance,stepSq,bond,sub_add_cancel]
  constructor <;> ring

theorem headCurrent {P : Block} {i : ℤ} {T : ℂ} {p : ℝ}
    (u : Complex.normSq T = 1) (h : Head P i T p) :
    source P i = ((deltaW-drag p:ℝ):ℂ)*Z T := by
  rw [source,stepSq,h.area,h.z,h.a,(h.coefficients u).2,Complex.star_def,
    Complex.conj_ofReal,strength,chi0,drag]
  push_cast
  ring

/-- Load at the advancing transverse front. The first sample is unchanged.
The following sample records the exact cumulative well and material terms. -/
def Front (P : Block) (i : ℤ) (T : ℂ) (p : ℝ) :=
  E P i = Z T ∧ M P i = Z T ∧ lineTag P i = Z T ∧
  source P i = ((deltaW-drag p:ℝ):ℂ)*Z T ∧
  density ((fields P.2).chi i) = 1444/5

theorem along {T : ℂ} {p : ℝ} {k N : ℕ} (s : ℤ)
    (u : Complex.normSq T = 1) (hp : 0 < p) (n : 2 ≤ N) (hk : 0 < k) (l : k ≤ N) :
    let P := run (launch s N T p) k
    Front P (s+k) T (if k=N then p else 0) ∧
    ∀ j, s+k < j → lineTag P j = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    obtain ⟨h,c⟩ := travel u hp n s m l
    rw [show s+(m:ℤ)+1 = s+↑(m+1) by omega] at h c
    have e := c _ le_rfl
    have z : psi (run (launch s N T p) (m+1)) (s+↑(m+1)) =
        face 1 (if m+1=N then p else 0) := by
      rw [e,deviceAt]
      by_cases d : m+1=N
      · subst N
        simp only [ite_true,rewind]
      rw [ite_eq_right (by omega : s+↑(m+1) ≠ s+(N:ℤ)),emptyDial,ite_eq_right d]
      simp [face]; rfl
    obtain ⟨q,_⟩ := contact u h z
    refine ⟨⟨?_,?_,?_,headCurrent u q,?_⟩,fun j hj => ?_⟩
    · rw [E,q.z,h.2.1,sub_zero]
    · rw [M,q.z,q.before,sub_zero]
    · exact (marks _ _).1.trans q.z
    · simp only [fields,q.r,q.z,(siteLoad p u).2]
    · exact (marks _ _).1.trans (h.1.2.2 j hj).2.2.2

theorem frontSame {P Q : Block} {i : ℤ} {T : ℂ} {p : ℝ}
    (h : ∀ j, i-1 ≤ j → j ≤ i+1 → matchAt P Q j)
    (f : Front Q i T p) : Front P i T p := by
  have a := h i (by omega) (by omega)
  have b := h (i+1) (by omega) le_rfl
  have c := h (i-1) le_rfl (by omega)
  have t := lineSame a
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at a b c
  obtain ⟨⟨_,_,_,pz⟩,⟨qa,qb,qr,qz⟩⟩ := a
  obtain ⟨_,⟨ra,rb,rr,rz⟩⟩ := b
  obtain ⟨_,⟨la,lb,lr,lz⟩⟩ := c
  simp only [Front,E,M,t,source,bond,det,loadTerm,radialCoefficient,fields,
    pz,qa,qb,qr,qz,ra,rb,rr,rz,la,lb,lr,lz]
  exact f

end
end LeanDarkEnergy.Station.CircularSector.Pulse
