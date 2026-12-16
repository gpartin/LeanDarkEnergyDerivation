import LeanDarkEnergy.RegionalDistribution

namespace LeanDarkEnergy.Stored
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
noncomputable section
open LeanDarkEnergy.Regional LeanDarkEnergy.PopulationBound
open Complex (normSq)

variable {d : ℝ} {N : ℕ}

/-- Retain more of the oscillator determinant for the kinetic bound. -/
theorem sharpSqueeze (t p : ℝ) (ht : 0 < t)
    (e : (40*t)^2 + 96/1000*p^2 ≤ p*(26*t)) : p < 180*t := by
  by_contra! k
  nlinarith only [e,mul_nonneg ht.le (sub_nonneg.mpr k),
    sq_nonneg (p-180*t),sq_pos_of_pos ht]

theorem sharpIntensity (h : LongRun d N) (n : ℕ) (hn : n ≤ N) :
    normSq (track d n).z < 180*d^5 := by
  have hd := h.small
  let q := track d n
  let w := W tick d q
  obtain ⟨_,l,u,_⟩ := shortfall h n hn
  have hp : normSq q.z ≤ 1 := by
    apply (two_sided h.toHorizon n hn).2.trans
    linarith [pow_le_pow_left₀ hd.le h.tiny 5]
  have low : 405/4096 ≤ w := by
    change 405/4096 ≤ tick^2*(b d (track d n).y + normSq (track d n).z)
    unfold tick
    linarith [Complex.normSq_nonneg (track d n).z]
  have up : w ≤ 410/4096 := by
    change tick^2*(b d (track d n).y + normSq q.z) ≤ _
    unfold tick
    linarith
  have coef : 96/1000 ≤ w*(1-w/4) := by
    have hmul := mul_le_mul low (show 974/1000 ≤ 1-w/4 by linarith)
      (by norm_num) (by linarith)
    linarith
  have aux (z v : ℂ) : normSq z * E w z v - (Concentration.link z v)^2 =
      (dot z v - (1-w/2)*normSq z)^2 + w*(1-w/4)*(normSq z)^2 := by
    simp only [E,Concentration.link,dot,Complex.normSq_apply,Complex.mul_im,
      Complex.conj_im,Complex.conj_re]
    ring
  have e := aux q.z q.old
  have hc : Concentration.link q.z q.old = 40*d^5 := by
    rw [show Concentration.link q.z q.old = _ from current tick d turn0 (seed d) n,
      spin,seed_sq hd]
    ring
  rw [hc] at e
  apply sharpSqueeze _ _ (pow_pos hd 5)
  apply le_trans _ (mul_le_mul_of_nonneg_left (energy_upper h n hn) (Complex.normSq_nonneg _))
  change (40*d^5)^2 + 96/1000*normSq q.z^2 ≤ normSq q.z * E w q.z q.old
  linarith only [e,mul_le_mul_of_nonneg_right coef (sq_nonneg (normSq q.z)),
    sq_nonneg (dot q.z q.old-(1-w/2)*normSq q.z)]


def waveSpeed (d : ℝ) (n : ℕ) := (32:ℂ)*((track d (n+1)).z-(track d n).old)
def radialSpeed (d : ℝ) (n : ℕ) :=
  32*(radius d (track d (n+1)).y - radius d ((track d n).y+(track d n).v))

theorem speed_link (d : ℝ) (n : ℕ) (hd : 0 < d) :
    Concentration.link (track d n).z (waveSpeed d n) = -2560*d^5 := by
  let q := track d n
  have hc : Concentration.link q.z q.old = 40*d^5 := by
    rw [show Concentration.link q.z q.old = _ from current tick d turn0 (seed d) n,
      spin,seed_sq hd]
    ring
  have eq (z a : ℂ) (f : ℝ) : Concentration.link z (32*((f:ℂ)*z-a-a)) =
      -64*Concentration.link z a := by
    simp [Concentration.link,Complex.mul_im,Complex.mul_re]
    ring
  change Concentration.link q.z (32*((phaseStep tick d q : ℂ)*q.z-q.old-q.old)) = _
  rw [eq,hc]; ring

theorem kinetic_floor (h : LongRun d N) (n : ℕ) (hn : n ≤ N) :
    18000*d^5 < normSq (waveSpeed d n)/2 := by
  have det (a b : ℂ) : (Concentration.link a b)^2 ≤ normSq a * normSq b := by
    simp only [Concentration.link,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
    nlinarith only [sq_nonneg (a.re*b.re+a.im*b.im)]
  have k := det (track d n).z (waveSpeed d n)
  rw [speed_link d n h.small] at k
  have t := pow_pos h.small 5
  apply lt_of_mul_lt_mul_left _ t.le
  linarith only [k,sq_pos_of_pos t,mul_le_mul_of_nonneg_right (sharpIntensity h n hn).le
    (Complex.normSq_nonneg (waveSpeed d n))]

theorem radial_cap (h : LongRun d N) (n : ℕ) (hn : n < N) :
    (radialSpeed d n)^2/2 ≤ 132*d^5 := by
  have hd := h.small
  have bound (k : ℕ) (hk : k ≤ N) : 0 ≤ (track d k).v ∧ (track d k).v ≤ 3/10*d^2 := by
    have step := controlled h.toHorizon k hk
    have m := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ N by exact_mod_cast hk)
      (show 0 ≤ scale tick d by unfold scale; positivity)
    have r : scale tick d*N = (6*19^2/64^2)/2*d^2 := by
      unfold scale tick
      linear_combination (6*19^2/64^2)/2*d^2*h.span
    exact ⟨le_trans (by unfold scale; positivity) step.2.2.1,
      by linarith only [m,r,step.2.2.2.1,sq_nonneg d]⟩
  have a := bound n hn.le
  have b := bound (n+1) hn
  have eq : radialSpeed d n = 304*d*((track d n).v+(track d (n+1)).v) := by
    have y : (track d (n+1)).y = (track d n).y - (track d (n+1)).v := rfl
    unfold radialSpeed radius
    rw [y]; ring
  have pos : 0 ≤ radialSpeed d n := by rw [eq]; have := a.1; have := b.1; positivity
  have cap : radialSpeed d n ≤ 183*d^3 := by
    rw [eq]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add a.2 b.2) hd.le,pow_pos hd 3]
  linarith only [pow_le_pow_left₀ pos cap 2,
    mul_le_mul_of_nonneg_left h.tiny (pow_pos hd 5).le,pow_pos hd 5]

end
end LeanDarkEnergy.Stored
