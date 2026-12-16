import LeanDarkEnergy.PulseClock

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

theorem beatSame {P Q : Block} {i : ℤ} (h : matchAt P Q i) :
    beatTag P i = beatTag Q i := by
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at h
  rw [(marks _ _).2,(marks _ _).2,h.2.1,h.2.2.1]

theorem lineSame {P Q : Block} {i : ℤ} (h : matchAt P Q i) :
    lineTag P i = lineTag Q i := by
  simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at h
  rw [(marks _ _).1,(marks _ _).1,h.2.2.2.2]

theorem transfer {P Q : Block} {i : ℤ} {T : ℂ} {p v : ℝ}
    (h : matchAt P Q i) (k : matchAt (step P) (step Q) i)
    (l : matchAt P Q (i+1)) (w : matchAt (step P) (step Q) (i+1))
    (m : Measured Q i T p v) : Measured P i T p v := by
  refine ⟨(lineSame h).trans m.tag,(beatSame h).trans m.beat,
    (lineSame k).trans m.second,?_,?_,?_,?_⟩
  · change delta (beatTag P i) (beatTag (step P) i) = _
    rw [beatSame h,beatSame k]
    exact m.clock
  · change delta (lineTag (step P) i) (lineTag P i) = _
    rw [lineSame k,lineSame h]
    exact m.light
  · have eq : (value P i).energy = (value Q i).energy := by
      simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at h k l w
      simp only [value,sample]
      apply Finset.sum_congr rfl
      intro d _
      split
      · simp only [localPower,read,axial,fields,‹c19Coord 0 d = 1›,
          h.1.2.2.1,h.1.2.2.2,h.2.2.2.1,h.2.2.2.2,k.2.2.2.1,k.2.2.2.2,
          l.1.2.2.1,l.1.2.2.2,l.2.2.2.1,l.2.2.2.2,w.2.2.2.1,w.2.2.2.2]
      · rfl
    rw [eq]
    exact m.power
  · simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at h k
    simp only [fields,h.2.2.2.1,h.2.2.2.2,k.2.2.2.1,k.2.2.2.2]
    exact m.rise

def lands (f : ℤ → Block) (P : Block) (a n : ℕ) (i : ℤ) :=
  ∀ j : ℤ, i-↑(a+n)-1 ≤ j → j ≤ i+↑(a+n)+2 → f j = seed P a

theorem measuredPatch {f : ℤ → Block} {P : Block} {a n : ℕ} {i : ℤ}
    {T : ℂ} {p v : ℝ} (h : lands f P a n i) (m : Measured (run P n) i T p v) :
    Measured (run (stitch f) (a+n)) i T p v := by
  apply transfer _ _ _ _ m
  · exact atPatch fun j l u => h j (by omega) (by omega)
  · rw [←succ,←succ,Nat.add_assoc]
    exact atPatch fun j l u => h j (by omega) (by omega)
  · exact atPatch fun j l u => h j (by omega) (by omega)
  · rw [←succ,←succ,Nat.add_assoc]
    exact atPatch fun j l u => h j (by omega) (by omega)

def patches (p : ℝ) (j : ℤ) : Block :=
  if j < 16 then seed (launch 0 4 (mark 0) p) 0
  else if j < 48 then seed (launch 32 2 (mark 2) p) 2
  else if j < 80 then seed (launch 64 2 (mark 4) p) 4
  else seed (dialAt 0) 0
def world (p : ℝ) := stitch (patches p)
def nowAt (P : Block) (i : ℤ) := record axial i (history P) 4
def signal (P : Block) (i : ℤ) := lineTag (run P 4) i
def age (P : Block) (i j : ℤ) := delta (signal P i) (signal P j)
def watch (P : Block) (a b : ℕ) := (collect (record axial 96 (history P)) a b).clock

theorem synced (p : ℝ) (n : ℕ) (hn : n ≤ 4) :
    beatTag (run (world p) n) 96 = ((rad^2:ℝ):ℂ)*mark n := by
  have h : matchAt (run (world p) n) (run (dialAt 0) n) 96 := by
    unfold world
    have e := atPatch (a:=0) (n:=n) (i:=96) (f:=patches p) (P:=dialAt 0) (by
      intro j l u
      simp [patches,show ¬j < 16 by omega,show ¬j < 48 by omega,show ¬j < 80 by omega])
    simpa only [Nat.zero_add] using e
  exact (beatSame h).trans (clockTag n 96)

theorem materialAge (p : ℝ) (a b : ℕ) (_h : a ≤ b) (u : b ≤ 4) :
    watch (world p) a b = ((b-a:ℕ):ℝ)*(Real.pi/4) := by
  have c (i : ℕ) (hi : i ∈ Finset.Ico a b) :
      (record axial 96 (history (world p)) i).clock = Real.pi/4 := by
    have t := (Finset.mem_Ico.mp hi).2
    change delta (beatTag (run (world p) i) 96) (beatTag (run (world p) (i+1)) 96) = _
    have pos := pow_pos radRule.1 2
    rw [synced p i (by omega),synced p (i+1) (by omega),phaseGap pos pos i 1 (by decide)]
    norm_num
  simp only [watch,collect]
  rw [Finset.sum_congr rfl c,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico]

end
end LeanDarkEnergy.Station.CircularSector.Pulse
