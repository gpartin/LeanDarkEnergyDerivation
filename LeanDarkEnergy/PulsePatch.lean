import LeanDarkEnergy.PulseRates

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

/- All events are prepared on just two global layers. Algebraic inversion
and finite dependence let us specify disjoint patches at different epochs. -/
abbrev Block := Amplitudes × Amplitudes
structure Point where
  a : ℂ
  b : ℂ
  r : ℂ
  z : ℂ

def get (q : Amplitudes) (i : ℤ) : Point := ⟨q.a i,q.b i,q.r i,q.z i⟩
def layer (v : ℤ → Point) : Amplitudes := ⟨fun i => (v i).a,fun i => (v i).b,
  fun i => (v i).r,fun i => (v i).z⟩
def pair (P : Block) (i : ℤ) := (get P.1 i, get P.2 i)
def stitch (f : ℤ → Block) : Block :=
  (layer (fun i => get (f i).1 i),layer (fun i => get (f i).2 i))
def step (P : Block) : Block := (P.2,next dt P.1 P.2)
def run (P : Block) (n : ℕ) := step^[n] P
def back (P : Block) : Block := (next dt P.2 P.1,P.1)
def seed (P : Block) (a : ℕ) := back^[a] P

theorem succ (P : Block) (n : ℕ) : run P (n+1) = step (run P n) :=
  Function.iterate_succ_apply' _ _ _
theorem later (P : Block) (a b : ℕ) : run P (a+b) = run (run P a) b := by
  rw [Nat.add_comm,run,Function.iterate_add_apply]; rfl

theorem undo (P : Block) : step (back P) = P := by
  rcases P with ⟨q,u⟩
  have h : next dt (next dt u q) q = u := by
    have extA {v w : Amplitudes} (a : v.a=w.a) (b : v.b=w.b)
        (r : v.r=w.r) (z : v.z=w.z) : v=w := by cases v; cases w; simp_all only
    apply extA <;> funext i <;> simp only [next,advance] <;> ring
  exact Prod.ext rfl h

theorem restore (P : Block) (n : ℕ) : run (seed P n) n = P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold seed run at *
    rw [Function.iterate_succ_apply' back,Function.iterate_succ_apply step,undo]
    exact ih

def history (P : Block) : WaveHistory := fun t => (fields (run P t).1,fields (run P t).2)
theorem free (P : Block) : Clump.Free axial dt (history P) := by
  intro t
  rw [history,succ,history,closed]
  rfl

def matchAt (P Q : Block) (i : ℤ) := pair P i = pair Q i
theorem matchStep {P Q : Block} (i : ℤ)
    (h : ∀ j, i-1 ≤ j → j ≤ i+1 → matchAt P Q j) :
    matchAt (step P) (step Q) i := by
  have e (j) (l : i-1 ≤ j) (u : j ≤ i+1) := h j l u
  have a := e i (by omega) (by omega)
  have b := e (i-1) le_rfl (by omega)
  have c := e (i+1) (by omega) le_rfl
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at a b c
  obtain ⟨⟨pa,pb,pr,pz⟩,⟨qa,qb,qr,qz⟩⟩ := a
  obtain ⟨_,⟨la,lb,lr,lz⟩⟩ := b
  obtain ⟨_,⟨ra,rb,rr,rz⟩⟩ := c
  simp only [matchAt,pair,step,get,next,bond,det,localS,loadTerm,radialCoefficient,fields,
    pa,pb,pr,pz,qa,qb,qr,qz,la,lb,lr,lz,ra,rb,rr,rz]

theorem cone (P Q : Block) (n : ℕ) (i : ℤ)
    (h : ∀ j : ℤ, i-n ≤ j → j ≤ i+n → matchAt P Q j) :
    matchAt (run P n) (run Q n) i := by
  induction n generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ n ih =>
    rw [succ,succ]
    apply matchStep
    intro j l u
    exact ih j (fun k a b => h k (by omega) (by omega))

theorem atPatch {f : ℤ → Block} {P : Block} {a n : ℕ} {i : ℤ}
    (h : ∀ j : ℤ, i-(↑(a+n):ℤ) ≤ j → j ≤ i+↑(a+n) → f j = seed P a) :
    matchAt (run (stitch f) (a+n)) (run P n) i := by
  have s := cone (stitch f) (seed P a) (a+n) i (by
    intro j l u
    change pair (f j) j = pair (seed P a) j
    rw [h j l u])
  rwa [later (seed P a),restore] at s

end
end LeanDarkEnergy.Station.CircularSector.Pulse
