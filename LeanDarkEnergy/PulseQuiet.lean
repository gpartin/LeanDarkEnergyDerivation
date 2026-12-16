import LeanDarkEnergy.PulseFront

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

abbrev Dial := ℂ × ℂ
abbrev Device := Dial × Dial
def psi (P : Block) (j : ℤ) : Device :=
  ((P.1.a j,P.1.b j),(P.2.a j,P.2.b j))
def motion (u v : Dial) : Dial :=
  let m := (density (vec v.1 v.2):ℂ)
  (advance dt u.1 v.1 (-m*v.1),advance dt u.2 v.2 (-m*v.2))
def tick (d : Device) : Device := (d.2,motion d.1 d.2)
def prior (d : Device) : Device := (motion d.2 d.1,d.1)
def face (T : ℂ) (p : ℝ) : Device :=
  ((-p,(-1+Complex.I)*((p:ℂ)*T)),(p,(p:ℂ)*T))

theorem rewind (d : Device) (n : ℕ) :
    tick^[n] (prior^[n] d) = d := by
  have inv (v : Device) : tick (prior v) = v := by
    rcases v with ⟨⟨a,b⟩,c,e⟩
    simp only [tick,prior,motion,advance,Prod.mk.injEq]
    and_intros <;> first | trivial | ring
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' prior,Function.iterate_succ_apply tick,inv,ih]

theorem emptyDial (n : ℕ) : tick^[n] 0 = 0 := by
  have t : tick 0 = 0 := by
    change tick ((0,0),(0,0)) = ((0,0),(0,0))
    simp [tick,motion,advance]
  exact Function.iterate_fixed t _

def quiet (P : Block) (j : ℤ) :=
  P.1.r j = 0 ∧ P.1.z j = 0 ∧ P.2.r j = 0 ∧ P.2.z j = 0

theorem blankTick {P : Block} {j : ℤ} (b : quiet P j) :
    psi (step P) j = tick (psi P j) := by
  have m : localS (fields P.2) j = density (vec (P.2.a j) (P.2.b j)) := by
    simp [localS,fields,b.2.2.1,b.2.2.2,Rising.densityVec]
  simp [psi,step,tick,motion,next,m,b.2.2.1,b.2.2.2]

theorem blankStep {P : Block} {j : ℤ} (b : quiet P j)
    (r : P.2.r (j-1) = 0) (e : quiet P (j+1))
    (cut : det P.2 (j-1) = 0 ∨ psi P j = 0) :
    (step P).2.r j = 0 ∧ (step P).2.z j = P.2.z (j-1) := by
  have here : det P.2 j = 0 := by simp [det,b.2.2.1,b.2.2.2]
  have there : det P.2 (j+1) = 0 := by simp [det,e.2.2.1,e.2.2.2]
  obtain ⟨orj,ozj,rj,zj⟩ := b
  have h : bond (det P.2) j = 0 ∨ P.2.a j = 0 ∧ P.2.b j = 0 := by
    rcases cut with l|l
    · left; simp [bond,l,here,there]
    · right; exact ⟨congrArg (fun t : Device => t.2.1) l,congrArg (fun t : Device => t.2.2) l⟩
  simp only [step,next,advance,stepSq,orj,ozj,rj,zj]
  rcases h with h|⟨a,c⟩
  · rw [h]
    simp [bond,r,rj,zj,e.2.2.1,e.2.2.2]
    ring
  · simp [a,c,bond,r,rj,zj,e.2.2.1,e.2.2.2]
    ring

def tagAt (P : Block) (i : ℤ) (T : ℂ) : Prop :=
  P.2.r i = 0 ∧ P.2.z i = Z T ∧ ∀ j, i < j → quiet P j
def strikes (P : Block) (i : ℤ) (T : ℂ) (L : ℝ) : Prop :=
  tagAt P i T ∧ P.1.z i = 0 ∧ det P.2 (i-1) = 0 ∧ P.2.z (i-1) = tailZ T L

theorem moves {P : Block} {i : ℤ} {T : ℂ} {L : ℝ}
    (h : tagAt P i T) (cut : det P.2 i = 0 ∨ psi P (i+1) = 0)
    (w : det (step P).2 i = 0) (k : (step P).2.z i = tailZ T L) :
    strikes (step P) (i+1) T L ∧
    ∀ j, i+1 ≤ j → psi (step P) j = tick (psi P j) := by
  have v := h.2.2 (i+1) (by omega)
  have f := blankStep v (by rw [add_sub_cancel_right]; exact h.1)
    (h.2.2 _ (by omega)) (by rw [add_sub_cancel_right]; exact cut)
  rw [add_sub_cancel_right,h.2.1] at f
  refine ⟨⟨⟨f.1,f.2,?_⟩,v.2.2.2,by rwa [add_sub_cancel_right],by rwa [add_sub_cancel_right]⟩,
    fun j hj => blankTick (h.2.2 j (by omega))⟩
  intro j l
  have a := h.2.2 j (by omega)
  have b := h.2.2 (j-1) (by omega)
  have e := blankStep a b.2.2.1 (h.2.2 _ (by omega))
    (Or.inl (by simp [det,b.2.2.1,b.2.2.2]))
  exact ⟨a.2.2.1,a.2.2.2,e.1,e.2.trans b.2.2.2⟩

theorem contact {P : Block} {i : ℤ} {T : ℂ} {L p : ℝ} (u : Complex.normSq T = 1)
    (h : strikes P i T L) (e : psi P i = face 1 p) :
    Head P i T p ∧ (step P).2.z i = tailZ T (L+deltaW-drag p) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := (show
    (P.1.a i = -(p:ℂ) ∧ P.1.b i = (-1+Complex.I)*((p:ℂ)*1)) ∧
    P.2.a i = p ∧ P.2.b i = (p:ℂ)*1 from by simpa only [psi,face,Prod.mk.injEq] using e)
  have r := h.1.2.2 (i+1) (by omega)
  have hh : Head P i T p := ⟨a,b,c,d,h.1.1,h.1.2.1,h.2.2.1,
    by simp [det,r.2.2.1,r.2.2.2],r.2.2.2⟩
  refine ⟨hh,?_⟩
  rw [hh.following u,h.2.1,h.2.2.2,tailZ,tailZ]
  push_cast
  ring

theorem relay {P : Block} {i : ℤ} {T : ℂ} {L : ℝ} (u : Complex.normSq T = 1)
    (h : strikes P i T L) (e : psi P i = 0) :
    strikes (step P) (i+1) T (L+deltaW) ∧
    ∀ j, i+1 ≤ j → psi (step P) j = tick (psi P j) := by
  have z : psi P i = face 1 0 := by rw [e]; simp [face]; rfl
  obtain ⟨q,f⟩ := contact u h z
  have a : det P.2 i = 0 := by simp [det,q.r,q.a]
  have b : det (step P).2 i = 0 := by
    rw [det,(q.clock u).1,(q.clock u).2]
    simp [ac,bc]
  apply moves h.1 (Or.inl a) b
  simpa [drag] using f

end
end LeanDarkEnergy.Station.CircularSector.Pulse
