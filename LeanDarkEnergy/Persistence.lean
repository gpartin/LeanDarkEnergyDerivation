import LeanDarkEnergy.Attainable

/-! A prefix condition, and the exact equations of the uniform-radius
quarter-phase carrier. Indices n refer to the current layer n+1. -/
namespace LeanDarkEnergy.Persistence
open LeanDarkEnergy.QuarterCell LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.CollectiveResponse LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.RelaxationWindow LeanDarkEnergy.FaceFamily
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.V37Substrate
open LeanDarkEnergy.SpatialRelease
noncomputable section

theorem every_prefix (x : History) (dt c : ℝ) (ht : 0 < dt) (N : ℕ)
    (pos : ∀ i < N, 0 < well (x i).2) :
    (∀ n < N, window dt x (n+1) = c) ↔
    (∀ n < N, stepData dt (x n) (x (n+1)) = c) := by
  have h (n : ℕ) (hn : n < N) : 0 < integrated x well (n+1) :=
    Finset.sum_pos (fun i hi => pos i (lt_of_le_of_lt
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hn))
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have e (n : ℕ) (hn : n < N) : window dt x (n+1) = c ↔
      inc (x (n+1))-inc (x 0) = c*(2*dt^2*integrated x well (n+1)) := by
    have := h n hn
    exact div_eq_iff (by positivity)
  have s (n : ℕ) (hn : n < N) : stepData dt (x n) (x (n+1)) = c ↔
      inc (x (n+1))-inc (x n) = c*(2*dt^2*well (x n).2) := by
    have := pos n hn
    exact div_eq_iff (by positivity)
  have add (n : ℕ) : integrated x well (n+1) = integrated x well n + well (x n).2 :=
    Finset.sum_range_succ _ _
  constructor
  · intro hw n hn
    apply (s n hn).mpr
    have b := (e n hn).mp (hw n hn)
    rw [add] at b
    cases n with
    | zero => simpa [integrated] using b
    | succ n =>
      have a := (e n (by omega)).mp (hw n (by omega))
      linarith
  · intro hs n hn
    apply (e n hn).mpr
    induction n with
    | zero => simpa [add,integrated] using (s 0 hn).mp (hs 0 hn)
    | succ n ih =>
      rw [add]
      linarith [ih (by omega),(s (n+1) hn).mp (hs _ hn)]

def D (r : ℝ) := 3*(361-r^2)^5/19^8
def B (r : ℝ) := (409/361)*r^2
def time (r : ℕ → ℝ) (n : ℕ) := r (n+1)^2 - r n^2
def change (r : ℕ → ℝ) (n : ℕ) := r (n+1)-r n
def q (z : ℕ → ℂ) (n : ℕ) := Complex.normSq (z (n+1))
def w (dt : ℝ) (r : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) :=
  dt^2*(B (r (n+1))+q z n)

structure Free (dt : ℝ) (r : ℕ → ℝ) (z : ℕ → ℂ) : Prop where
  chi : ∀ n, change r (n+1) - change r n =
    dt^2*r (n+1)*(D (r (n+1))-(409/361)*q z n)
  psi : ∀ n, z (n+2) = (↑(2-w dt r z n : ℝ) : ℂ)*z (n+1)-z n

def sample (r : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) :=
  PreparedSplit.init (r n) 0 (z n)
def trace (r : ℕ → ℝ) (z : ℕ → ℂ) : History :=
  fun n => (sample r z n,sample r z (n+1))

theorem from_native (dt : ℝ) (r : ℕ → ℝ) (z : ℕ → ℂ)
    (live : ∀ n, sample r z (n+2) = push grid dt (sample r z n) (sample r z (n+1)))
    (nz : ∀ n, z (n+1) ≠ 0) : Free dt r z := by
  have key (n : ℕ) := CapacityBridge.native grid phase unit PreparedSplit.symbol
    (z (n+1)) (nz n) (r (n+1)) 0
  constructor
  · intro n
    have h := congrArg (fun a : State Site => a.chi 0 0) (live n)
    simp only [sample,← PreparedSplit.identify,push,(key n).2] at h
    simp [PopulationBound.stepVector,CapacityBridge.state,carrierState,axisChi,c3Scale,
      BalancedCarrier.chiForcePerAmplitude,BalancedCarrier.spatialFactor,chi0] at h
    unfold change D q
    apply Complex.ofReal_injective
    push_cast
    linear_combination h
  · intro n
    have h := congrArg (fun a : State Site => a.psi 0 1) (live n)
    simp only [sample,← PreparedSplit.identify,push,(key n).1] at h
    have zero : phase 0 = 1 := by
      have e : root 0 = 1 := rfl
      simp [phase,e]
    simp [PopulationBound.stepVector,CapacityBridge.state,carrierState,transversePsi,c3Scale,
      BalancedCarrier.carrierFrequencySq,chi0,zero] at h
    rw [h]
    unfold w B q
    push_cast
    ring

theorem inc_time (r : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) :
    inc (trace r z n) = PreparedSplit.count*time r n := by
  simp only [inc,trace,sample,← PreparedSplit.identify,LiveResponse.sum_radius,time]
  ring

theorem charge (r : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) :
    well (trace r z n).2 = PreparedSplit.count*r (n+1)^2*D (r (n+1)) :=
  (carrier _ _).1

theorem balance (dt : ℝ) (r : ℕ → ℝ) (z : ℕ → ℂ) (hf : Free dt r z) (n : ℕ) :
    time r (n+1)-time r n = change r (n+1)^2 + change r n^2 +
      2*dt^2*r (n+1)^2*(D (r (n+1))-(409/361)*q z n) := by
  have h := hf.chi n
  unfold time change at *
  linear_combination 2*r (n+1)*h

end
end LeanDarkEnergy.Persistence
