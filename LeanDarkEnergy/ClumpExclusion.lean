import LeanDarkEnergy.ClumpWindow

namespace LeanDarkEnergy.Clump
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.GeometryAudit LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.CollectiveResponse
noncomputable section
variable {S : Type} [Fintype S]

/-- Use the actual increment of total squared chi, including both motion links. -/
def response (dt : ℝ) (x : ℕ → State S × State S) (k : ℕ) :=
  (inc (x k) - inc (x 0)) / base dt x k

def Tracks (dt : ℝ) (x : ℕ → State S × State S) (m : ℕ) (lo hi : ℝ) :=
  ∀ k, 0 < k → k ≤ m → 0 < base dt x k ∧ lo ≤ response dt x k ∧ response dt x k ≤ hi

def allowance (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S)
    (a n : ℕ) (lo hi : ℝ) :=
  (1-lo)*(base dt x (a+n)-base dt x a) + (hi-lo)*base dt x a + net g dt x a n

theorem necessary_allowance (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt lo hi : ℝ) (live : Free g dt x) (ha : 0 < a)
    (h : Tracks dt x (a+n) lo hi) :
    2*dt^2*demandSum g x a n ≤ allowance g dt x a n lo hi := by
  obtain ⟨hs,_,u⟩ := h a ha (by omega)
  obtain ⟨he,l,_⟩ := h (a+n) (by omega) le_rfl
  unfold response at u l
  unfold allowance
  linarith only [(div_le_iff₀ hs).mp u,(le_div_iff₀ he).mp l,allocation g x a n dt live]

/-- Quantitative escape condition without a duration threshold. -/
theorem required_slope (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt A lo hi : ℝ) (live : Free g dt x) (ht : 0 < dt) (ha : 0 < a)
    (w : Window x a n dt A) (h : Tracks dt x (a+n) lo hi) :
    2*dt^2*760*A*n - (751/350)*allowance g dt x a n lo hi ≤
      slope (x (a+n)) - slope (x a) := by
  have m := necessary_allowance g x a n dt lo hi live ha h
  unfold demandSum at m
  linarith only [m,cumulative_bound g x a n dt A live ht w]

theorem exclusion (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt A lo hi : ℝ) (live : Free g dt x) (ht : 0 < dt)
    (ha : 0 < a) (hA : 0 < A) (hn : 1/32 ≤ n*dt^2)
    (w : Window x a n dt A)
    (slow : slope (x (a+n)) - slope (x a) ≤ 4*A)
    (cap : allowance g dt x a n lo hi ≤ 2*dt^2*320*A*n) :
    ¬ Tracks dt x (a+n) lo hi := by
  intro h
  have r := required_slope g x a n dt A lo hi live ht ha w h
  linarith only [r,cap,slow,long_window dt A n hA hn]

theorem band_excluded (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt A : ℝ) (live : Free g dt x) (ht : 0 < dt)
    (ha : 0 < a) (hA : 0 < A) (hn : 1/32 ≤ n*dt^2)
    (w : Window x a n dt A)
    (slow : slope (x (a+n)) - slope (x a) ≤ 4*A)
    (cap : 33/100*(base dt x (a+n)-base dt x a) + 3/100*base dt x a +
      net g dt x a n ≤ 2*dt^2*320*A*n) :
    ¬ Tracks dt x (a+n) (67/100) (70/100) := by
  apply exclusion g x a n dt A _ _ live ht ha hA hn w slow
  unfold allowance
  linarith only [cap]

theorem exact_excluded (g : C19Lattice S) (x : ℕ → State S × State S)
    (a n : ℕ) (dt A : ℝ) (live : Free g dt x) (ht : 0 < dt)
    (ha : 0 < a) (hA : 0 < A) (hn : 1/32 ≤ n*dt^2)
    (w : Window x a n dt A)
    (slow : slope (x (a+n)) - slope (x a) ≤ 4*A)
    (cap : 6/19*(base dt x (a+n)-base dt x a) +
      net g dt x a n ≤ 2*dt^2*320*A*n) :
    ¬ (∀ k, 0 < k → k ≤ a+n → 0 < base dt x k ∧ response dt x k = 13/19) := by
  intro h
  apply exclusion g x a n dt A (13/19) (13/19) live ht ha hA hn w slow
  · unfold allowance
    linarith only [cap]
  intro k hk hm
  obtain ⟨b,e⟩ := h k hk hm
  exact ⟨b,e.ge,e.le⟩

end
end LeanDarkEnergy.Clump
