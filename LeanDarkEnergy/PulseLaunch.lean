import LeanDarkEnergy.PulseQuiet

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

/-- Two-layer event data. Only the detector has a nonzero material
preparation ahead of the source. Its preparation is obtained by inversion
of the free dark clock law. -/
def deviceAt (s : ℤ) (N : ℕ) (p : ℝ) (j : ℤ) : Device :=
  if j=s+N then prior^[N] (face 1 p) else 0

def launch (s : ℤ) (N : ℕ) (T : ℂ) (p : ℝ) : Block :=
  (layer (fun j => if j=s then
    ⟨-p,(-1+Complex.I)*((p:ℂ)*1),beforeR p T,beforeZ p T⟩ else
    let v := (deviceAt s N p j).1
    ⟨v.1,v.2,0,0⟩),
   layer (fun j => if j=s then
    ⟨p,(p:ℂ)*1,0,Z T⟩ else
    let v := (deviceAt s N p j).2
    ⟨v.1,v.2,0,0⟩))

variable {s : ℤ} {N : ℕ} {T : ℂ} {p : ℝ}

theorem outside {j : ℤ} (h : j ≠ s) :
    quiet (launch s N T p) j ∧ psi (launch s N T p) j = deviceAt s N p j := by
  simp [launch,layer,h,quiet,psi]

theorem emit (u : Complex.normSq T = 1) (hp : 0 < p) (n : 2 ≤ N) (s : ℤ) :
    let P := launch s N T p
    Head P s T p ∧ P.1.z s = beforeZ p T ∧ (step P).2.z s = tailZ T amp ∧
    (∀ j, s < j → quiet P j) ∧ strikes (step P) (s+1) T amp ∧
    ∀ j, s+1 ≤ j → psi (step P) j = tick (deviceAt s N p j) := by
  let P := launch s N T p
  have a : quiet P (s-1) := (outside (by omega : s-1 ≠ s)).1
  have b : quiet P (s+1) := (outside (by omega : s+1 ≠ s)).1
  have c : P.1.z s = beforeZ p T ∧ P.1.r s = beforeR p T := by simp [P,launch,layer]
  have h : Head P s T p := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,b.2.2.2⟩
    all_goals first | simp only [det,a.2.2.1,a.2.2.2,b.2.2.1,b.2.2.2,zero_mul,sub_zero]
                    | simp [P,launch,layer]
  have k : (step P).2.z s = tailZ T amp := by
    rw [h.following u,a.2.2.2,c.1,beforeZ]
    ring
  have m := h.rear hp u c.2 a.2.2.1 b.2.2.1 k
  have l : tagAt P s T := ⟨h.r,h.z,fun j jg => (outside jg.ne').1⟩
  have v : psi P (s+1) = 0 := by
    rw [show psi P (s+1) = _ from (outside (N:=N) (p:=p) (T:=T) (by omega : s+1 ≠ s)).2]
    simp [deviceAt,show s+1 ≠ s+(N:ℤ) by omega]
  obtain ⟨r,d⟩ := moves l (Or.inr v) m k
  exact ⟨h,c.1,k,l.2.2,r,fun j jg => (d j jg).trans (congrArg tick (outside (by omega : j ≠ s)).2)⟩

theorem travel (u : Complex.normSq T = 1) (hp : 0 < p) (n : 2 ≤ N) (s : ℤ)
    (m : ℕ) (hm : m+1 ≤ N) :
    let P := run (launch s N T p) (m+1)
    strikes P (s+↑m+1) T (amp+m*deltaW) ∧
    ∀ j, s+↑m+1 ≤ j → psi P j = tick^[m+1] (deviceAt s N p j) := by
  induction m with
  | zero =>
    have h := (emit u hp n s).2.2.2.2
    simp only [Nat.cast_zero,zero_mul,add_zero]
    exact h
  | succ m ih =>
    obtain ⟨h,l⟩ := ih (by omega)
    have d : psi (run (launch s N T p) (m+1)) (s+m+1) = 0 := by
      rw [l _ le_rfl]
      rw [deviceAt,ite_eq_right (by omega : s+(m:ℤ)+1 ≠ s+N),emptyDial]
    obtain ⟨r,k⟩ := relay u h d
    rw [succ (launch s N T p) (m+1)]
    push_cast
    rw [← add_assoc s, show amp+((m:ℝ)+1)*deltaW = amp+m*deltaW+deltaW by ring]
    refine ⟨r,fun j jg => ?_⟩
    rw [k j jg,l j (by omega),Function.iterate_succ_apply' tick (m+1)]

theorem receive (u : Complex.normSq T = 1) (hp : 0 < p) (n : 2 ≤ N) (s : ℤ) :
    let P := run (launch s N T p) N
    Head P (s+N) T p ∧ P.1.z (s+N) = 0 ∧
    (step P).2.z (s+N) = tailZ T (boost p N) ∧
    (∀ j, s+N < j → quiet P j) := by
  cases N with
  | zero => omega
  | succ m =>
    obtain ⟨h,c⟩ := travel u hp n s m le_rfl
    rw [show s+(m:ℤ)+1 = s+↑(m+1) by omega] at h c
    have e := c _ le_rfl
    rw [deviceAt,ite_eq_left (by rfl),rewind] at e
    obtain ⟨q,w⟩ := contact u h e
    rw [show amp+(m:ℝ)*deltaW+deltaW-drag p = boost p (m+1) by
      unfold boost; push_cast; ring] at w
    exact ⟨q,h.2.1,w,h.1.2.2⟩

end
end LeanDarkEnergy.Station.CircularSector.Pulse
