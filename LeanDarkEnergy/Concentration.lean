import LeanDarkEnergy.PlaneTransfer

/-! P2. Real initial profiles, centered release, and finite radial budget. -/
namespace LeanDarkEnergy.Concentration
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.PsiPhaseCurrent
noncomputable section

def link (x y : ℂ) := (starRingEnd ℂ x * y).im
def advance (dt a acc v : ℝ) : ℂ :=
  (a:ℂ)+(dt:ℂ)^2*acc/2-Complex.I*dt*v*a

theorem zero_initial (x y : ℝ) : link x y = 0 := by simp [link]

theorem centered_release (dt a acc v : ℝ) :
    2*(a:ℂ)-advance dt a acc (-v)+(dt:ℂ)^2*acc = advance dt a acc v := by
  unfold advance
  push_cast
  ring

theorem first_flux (dt a b r s f g v w : ℝ) :
    link ((r:ℂ)*advance dt a (a*f) v) ((s:ℂ)*advance dt b (b*g) w) =
    r*s*a*b*dt*(v*(1+dt^2*g/2)-w*(1+dt^2*f/2)) := by
  simp [link,advance,Complex.mul_im,Complex.mul_re,pow_two,div_eq_mul_inv]
  ring

theorem release_outward (dt a b r s f g v w : ℝ)
    (ht : 0 < dt) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s)
    (hf : f ≤ g) (hpos : 0 < 1+dt^2*f/2) (hv : w < v) (hw : 0 ≤ w) :
    0 < link ((r:ℂ)*advance dt a (a*f) v) ((s:ℂ)*advance dt b (b*g) w) := by
  rw [first_flux]
  apply mul_pos (by positivity)
  apply sub_pos.mpr
  have hx : 1+dt^2*f/2 ≤ 1+dt^2*g/2 := by
    gcongr
  exact (mul_le_mul_of_nonneg_left hx hw).trans_lt
    (mul_lt_mul_of_pos_right hv (lt_of_lt_of_le hpos hx))

theorem faster_centered (x y u v w : ℝ) (hv : v^2 = x*(1-u*x))
    (hw : w^2 = y*(1-u*y)) (hxy : y < x) (hs : u*(x+y)<1)
    (hn : 0 ≤ v) (hm : 0 ≤ w) : w < v := by
  have h : w^2 < v^2 := by
    rw [hv,hw]
    nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hs)]
  by_contra! hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ w+v by linarith)]

theorem uniform_chi_peak (p q b k i j : ℝ)
    (hp : q < p) (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : j ≤ 0) :
    -(p+b)-k*i < -(q+b)-k*j := by
  nlinarith [mul_nonneg hk hi, mul_nonpos_of_nonneg_of_nonpos hk hj]

variable {S : Type} [Fintype S]
theorem well_bound (g : C19Lattice S) (q : State S) (i : S) :
    radialWell (density (q.chi i)) ≤ potential g q := by
  let loc := fun j => radialWell (density (q.chi j)) +
    density (q.chi j)*density (q.psi j)/2 + density (q.psi j)^2/4
  have nonneg : ∀ j, 0 ≤ loc j := by
    intro j
    have ha := positive_density (q.chi j)
    have hb := positive_density (q.psi j)
    unfold loc radialWell chi0
    positivity
  have hi : radialWell (density (q.chi i)) ≤ loc i := by
    have ha := positive_density (q.chi i)
    have hb := positive_density (q.psi i)
    unfold loc
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hl : loc i ≤ ∑ j, loc j :=
    Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ i)
  unfold potential
  refine le_trans (hi.trans hl) ?_
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun e _ =>
    mul_nonneg (by have := positive_weight e.2; positivity) (positive_density _)))
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ =>
    mul_nonneg (by have := positive_weight e.2; unfold chi0; positivity) (positive_density _))

theorem bounded_rise (g : C19Lattice S) (q : ℕ → State S) (i : S)
    (E rate : ℝ) (he : ∀ n, potential g (q n) ≤ E) (hr : 0 < rate) :
    ¬ ∀ n, density ((q n).chi i)+rate ≤ density ((q (n+1)).chi i) := by
  intro h
  let m := 4*chi0^8*E
  obtain ⟨n,hn⟩ := exists_nat_gt ((chi0^2+|m|+1)/rate)
  have hd := (div_lt_iff₀ hr).mp hn
  have hs := finite_budget (fun k => -density ((q k).chi i)) rate n
    (fun k _ => by linarith [h k])
  let t := density ((q n).chi i)-chi0^2
  have h1 : |m|+1 < t := by
    unfold t
    linarith [positive_density ((q 0).chi i)]
  have h2 : 1 ≤ t := by linarith [abs_nonneg m]
  have ht : t^6 ≤ m := by
    have hb := (well_bound g (q n) i).trans (he n)
    unfold radialWell at hb
    unfold t m
    rw [mul_comm]
    exact (div_le_iff₀ (by unfold chi0; positivity)).mp hb
  have ht' : t ≤ t^6 := by
    simpa using (pow_le_pow_right₀ h2 (by decide : 1 ≤ (6:ℕ)))
  linarith [le_abs_self m]

end
end LeanDarkEnergy.Concentration
