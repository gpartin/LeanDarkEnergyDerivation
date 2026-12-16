import LeanDarkEnergy.PreparedSplit

/-! Separate the time links for the rotating component at fixed load.
All identities here are for the launch, without probes. -/
namespace LeanDarkEnergy.FixedDensity
open LeanDarkEnergy.QuarterCell LeanDarkEnergy.PreparedSplit
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.NonuniformBudget
noncomputable section

def drive (b p : ℝ) := 3*(361-b)^5/19^8 - (409/361)*p
def rest (x y : Site → C3) :=
  ∑ i, (Complex.normSq (y i 0-x i 0) + Complex.normSq (y i 2-x i 2))

theorem split (x y : Site → C3) :
    move x y = rest x y + ∑ i, Complex.normSq (y i 1-x i 1) := by
  unfold move rest
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [density,difference,Fin.sum_univ_succ]
  ring

theorem launch (r e dt : ℝ) (z v : ℂ) (old : Site → C3)
    (hu : Complex.normSq v = 1)
    (hr : v.re = 1-dt^2*frequency r e z/2)
    (ho : ∀ i, old i 1 = v*(init r e z).chi i 1) :
    let q := init r e z
    let nxt := stepChi grid q old dt
    total nxt - 2*total q.chi + total old =
      rest q.chi nxt + rest q.chi old +
      2*dt^2*count*r^2*drive (r^2+e^2) (Complex.normSq z) := by
  dsimp only
  rw [second_change,split,split]
  have ha : (∑ i, Complex.normSq (stepChi grid (init r e z) old dt i 1 -
      (init r e z).chi i 1)) + (∑ i, Complex.normSq (old i 1-(init r e z).chi i 1)) =
      count * (2*dt^2*frequency r e z*e^2) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [fun i => (angular_start r e dt z v i hu hr old (ho i)).2]
    simp [count]
  have hc : budget grid (init r e z) + count * frequency r e z * e^2 =
      count * r^2 * drive (r^2+e^2) (Complex.normSq z) := cancellation r e z
  linear_combination ha + 2*dt^2*hc

/-- Loss relative to zero tilt at the same density and load. -/
theorem relative_loss (r e p : ℝ) (hb : 0 < r^2+e^2)
    (hd : drive (r^2+e^2) p ≠ 0) :
    1-r^2*drive (r^2+e^2) p / ((r^2+e^2)*drive (r^2+e^2) p) =
    e^2/(r^2+e^2) := by
  field_simp
  ring

theorem at_share (r e : ℝ) (z : ℂ) (hb : 0 < r^2+e^2)
    (h : 19*(load (init r e z)+
         LeanDarkEnergy.RelaxationSplit.drag false grid (init r e z)) =
         13*LeanDarkEnergy.RelaxationSplit.resistance grid (init r e z)) :
    e^2/(r^2+e^2) ≤ Complex.normSq z / 104 := by
  have eq := (balance r e z).mp h
  rw [div_le_iff₀ hb]
  linarith [mul_nonneg (sq_nonneg r) (Complex.normSq_nonneg z)]

end
end LeanDarkEnergy.FixedDensity
