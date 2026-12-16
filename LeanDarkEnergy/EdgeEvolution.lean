import LeanDarkEnergy.EdgeResponse

/-! Exact two-layer change of the radial opposition carried by edge bonds. -/
namespace LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open Complex (normSq)
noncomputable section

variable {S : Type}

def shiftField (a b : S → C3) := fun i => difference (a i) (b i)
def psiPart (a b : State S) := fun i =>
  standardCross (a.chi i) (shiftField a.psi b.psi i)
def chiPart (a b : State S) := fun i =>
  standardCross (shiftField a.chi b.chi i) (a.psi i)
def jointPart (a b : State S) := fun i =>
  standardCross (shiftField a.chi b.chi i) (shiftField a.psi b.psi i)

theorem area_change (a b : State S) (i : S) :
    shiftField (crossAreaField a) (crossAreaField b) i =
    c3Add (c3Add (psiPart a b i) (chiPart a b i)) (jointPart a b i) := by
  funext j
  fin_cases j <;> simp [shiftField,crossAreaField,c3Add,psiPart,chiPart,jointPart,
    difference,standardCross] <;> ring

def jump (g : C19Lattice S) (x : S → C3) (i : S) (d : C19Neighbor) :=
  difference (x i) (x (g.neighbor i d))

theorem polar (g : C19Lattice S) (x y : S → C3) (i : S) (d : C19Neighbor) :
    realPair (c3Add (jump g x i d) (jump g y i d)) (jump g (shiftField x y) i d) =
      density (jump g y i d) - density (jump g x i d) := by
  unfold realPair density
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [c3Add,jump,shiftField,difference,Complex.mul_re,Complex.normSq_apply]
  ring

variable [Fintype S]

def pairSum (g : C19Lattice S) (x y v : S → C3) :=
  ∑ i, ∑ d, weight false d *
    realPair (c3Add (jump g x i d) (jump g y i d)) (jump g v i d)

theorem pair_add (g : C19Lattice S) (x y v w : S → C3) :
    pairSum g x y (fun i => c3Add (v i) (w i)) =
    pairSum g x y v + pairSum g x y w := by
  unfold pairSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  rw [← mul_add]
  apply congrArg (fun t : ℝ => weight false d * t)
  unfold realPair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [jump,c3Add,difference,Complex.mul_re]
  ring

theorem shell_change (g : C19Lattice S) (x y : S → C3) :
    shell false g y - shell false g x = pairSum g x y (shiftField x y) := by
  unfold pairSum
  simp_rw [polar]
  simp only [shell,jump,mul_sub,Finset.sum_sub_distrib]

def turnWork (g : C19Lattice S) (a b : State S) (v : S → C3) :=
  pairSum g (crossAreaField a) (crossAreaField b) v / chi0^2

def edgeChange (g : C19Lattice S) (a b : State S) :=
  turnWork g a b (psiPart a b) + turnWork g a b (chiPart a b) +
  turnWork g a b (jointPart a b) + pairSum g a.chi b.chi (shiftField a.chi b.chi)

theorem change_exact (g : C19Lattice S) (a b : State S) :
    drag false g b - drag false g a = edgeChange g a b := by
  have h := shell_change g (crossAreaField a) (crossAreaField b)
  rw [show shiftField (crossAreaField a) (crossAreaField b) =
        (fun i => c3Add (c3Add (psiPart a b i) (chiPart a b i)) (jointPart a b i))
        from funext (area_change a b),pair_add,pair_add] at h
  unfold drag edgeChange turnWork
  rw [← shell_change,← add_div,← add_div,← h]
  ring

def gain (g : C19Lattice S) (dt : ℝ) (p : State S × State S) :=
  edgeChange g p.2 (push g dt p.1 p.2)

def accumulated (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S) (n : ℕ) :=
  ∑ j ∈ Finset.range n, gain g dt (x j)

theorem edge_path (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S)
    (live : Clump.Free g dt x) (n : ℕ) :
    drag false g (x n).2 = drag false g (x 0).2 + accumulated g dt x n := by
  unfold accumulated gain
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,← change_exact,live n]
    dsimp only
    linarith

theorem weighted (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S)
    (live : Clump.Free g dt x) (n : ℕ) :
    CollectiveResponse.integrated x (drag false g) n =
      n * drag false g (x 0).2 +
      ∑ j ∈ Finset.range n, ((n:ℝ)-1-j) * gain g dt (x j) := by
  unfold CollectiveResponse.integrated
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,edge_path g dt x live n]
    push_cast
    have k (j : ℕ) : ((n:ℝ)+1-1-j)*gain g dt (x j) =
        ((n:ℝ)-1-j)*gain g dt (x j) + gain g dt (x j) := by ring
    simp_rw [k]
    rw [Finset.sum_add_distrib]
    unfold accumulated
    ring

theorem recovery_path (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S)
    (live : Clump.Free g dt x) (n : ℕ) :
    inc (x n) - inc (x 0) = CollectiveResponse.links g dt x n +
    2*dt^2*(CollectiveResponse.integrated x center n -
      CollectiveResponse.integrated x (drag true g) n - n*drag false g (x 0).2 -
      ∑ j ∈ Finset.range n, ((n:ℝ)-1-j)*gain g dt (x j)) := by
  have h := cumulative g dt x live n
  have c := weighted g dt x live n
  unfold CollectiveResponse.integrated at c ⊢
  unfold CollectiveResponse.links
  rw [c] at h
  linarith only [h]

end
end LeanDarkEnergy.EdgeEvolution
