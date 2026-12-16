import LeanDarkEnergy.PulsePath

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

structure Trip (P : Block) (s : ℤ) (a N : ℕ) (p : ℝ) : Prop where
  start : Measured (run P a) s (mark a) p amp
  finish : Measured (run P (a+N)) (s+N) (mark a) p (boost p N)
  silent : ∀ k < N, lineTag (run P (a+k)) (s+N) = 0
  motion : ∀ k, 0 < k → k ≤ N →
    Front (run P (a+k)) (s+k) (mark a) (if k=N then p else 0)
  change : lineTag (step (run P (a+N))) (s+N) - lineTag (step (run P a)) s =
    (((N:ℝ)*deltaW-drag p:ℝ):ℂ) * lineTag (run P a) s

theorem trip {p : ℝ} (hp : p ∈ domain) (s : ℤ) (a N : ℕ) (n : 2 ≤ N)
    (h : ∀ j : ℤ, s-↑(a+N)-1 ≤ j → j ≤ s+↑N+↑(a+N)+2 →
      patches p j = seed (launch s N (mark a) p) a) :
    Trip (world p) s a N p := by
  have u := marked a
  have pos := (bounds hp).1
  have beginM : Measured (run (world p) a) s (mark a) p amp :=
    measuredPatch (a:=a) (n:=0) (P:=launch s N (mark a) p)
      (fun j l v => h j (by omega) (by omega)) (sent u hp n s)
  have endM : Measured (run (world p) (a+N)) (s+N) (mark a) p (boost p N) :=
    measuredPatch (a:=a) (n:=N) (fun j l v => h j (by omega) (by omega))
      (arrived u hp n s)
  refine ⟨beginM,endM,?_,?_,?_⟩
  · intro k l
    have z := atPatch (a:=a) (n:=k) (P:=launch s N (mark a) p)
      (i:=s+N) (f:=patches p) (fun j r v => h j (by omega) (by omega))
    rw [world,lineSame z]
    by_cases d : k=0
    · subst k
      rw [(marks _ _).1]
      exact (outside (T:=mark a) (N:=N) (p:=p) (by omega : s+(N:ℤ) ≠ s)).1.2.2.2
    exact (along s u pos n (Nat.pos_of_ne_zero d) l.le).2 _ (by omega)
  · intro k lo hi
    apply frontSame _ (along s u pos n lo hi).1
    intro i l v
    exact atPatch (a:=a) (n:=k) (fun j r t => h j (by omega) (by omega))
  · rw [beginM.second,endM.second,beginM.tag,tailZ,tailZ,boost]
    push_cast
    ring

theorem farTrip {p : ℝ} (hp : p ∈ domain) : Trip (world p) 0 0 4 p := by
  apply trip hp _ _ _ (by decide)
  intro j _ u
  rw [patches,ite_eq_left (by omega : j < 16)]

theorem nearTrip {p : ℝ} (hp : p ∈ domain) : Trip (world p) 32 2 2 p := by
  apply trip hp _ _ _ (by decide)
  intro j l u
  rw [patches,ite_eq_right (by omega : ¬ j < 16),ite_eq_left (by omega : j < 48)]

theorem reference {p : ℝ} (hp : p ∈ domain) :
    Measured (run (world p) 4) 64 (mark 4) p amp := by
  apply measuredPatch (a:=4) (n:=0) (P:=launch 64 2 (mark 4) p) _ (sent (marked 4) hp (by decide) 64)
  intro j l u
  rw [patches,ite_eq_right (by omega : ¬ j < 16),ite_eq_right (by omega : ¬ j < 48),
    ite_eq_left (by omega : j < 80)]

theorem decode {P : Block} {i j : ℤ} {n : ℕ} (_h : n ≤ 2)
    (s : signal P i = Z (mark n)) (t : signal P j = Z (mark (n+2))) :
    age P i j = Real.pi/2 := by
  have a : 0 < Real.sqrt (722/5) := by positivity
  rw [age,s,t,Z,Z,phaseGap a a n 2 (by decide)]
  push_cast
  ring

theorem timing {p : ℝ} (hp : p ∈ domain) :
    age (world p) 4 34 = watch (world p) 0 2 ∧
    age (world p) 34 64 = watch (world p) 2 4 ∧
    age (world p) 4 34 = Real.pi/2 ∧ age (world p) 34 64 = Real.pi/2 := by
  have f : signal (world p) 4 = Z (mark 0) := (farTrip hp).finish.tag
  have n : signal (world p) 34 = Z (mark 2) := (nearTrip hp).finish.tag
  have r : signal (world p) 64 = Z (mark 4) := (reference hp).tag
  have a := decode (n:=0) (by decide) f n
  have b := decode (n:=2) (by decide) n r
  rw [a,b,materialAge p 0 2 (by decide) (by decide),materialAge p 2 4 (by decide) (by decide)]
  norm_num
  ring

end
end LeanDarkEnergy.Station.CircularSector.Pulse
