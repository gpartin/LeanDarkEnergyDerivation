import LeanDarkEnergy.FaceSelection
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Independent native endpoint changes and the centered K=24 tilt. -/
namespace LeanDarkEnergy.VectorClosure
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.FaceSelection
noncomputable section

def kicked (a b c d : C3) (e : ℝ) :=
  standardCross (fun j => c j + (e:ℂ)*a j)
    (fun j => d j + (e:ℂ)*Complex.I*b j)

theorem paired_area (a b c d : C3) (e : ℝ) (j : Fin 3) :
    kicked a b c d e j + kicked a b c d (-e) j =
      2*standardCross c d j + 2*(e:ℂ)^2*Complex.I*standardCross a b j := by
  fin_cases j <;> simp [kicked,standardCross] <;> ring

theorem paired_current (a b c d : C3) (e : ℝ) :
    let v := standardCross a b
    phaseInflow 1 v (kicked a b c d e) + phaseInflow 1 v (kicked a b c d (-e)) =
      2*phaseInflow 1 v (standardCross c d) + 4/chi0^2 * e^2 * density v := by
  let v := standardCross a b
  have h : imagPair v (kicked a b c d e) + imagPair v (kicked a b c d (-e)) =
      2*imagPair v (standardCross c d) + 2*e^2*density v := by
    unfold imagPair density
    rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Complex.add_im,← mul_add,paired_area]
    simp [v,Complex.mul_im,Complex.mul_re,Complex.normSq_apply,pow_two]
    ring
  dsimp only
  unfold phaseInflow
  unfold v at h
  linear_combination (2/chi0^2)*h

/-- Distinct endpoints may be varied independently. Even when the
linear sensitivity vanishes, quadratic sensitivity survives. -/
theorem no_open_silence (a b c d : C3)
    (ha : 0 < density (standardCross a b))
    (hz : phaseInflow 1 (standardCross a b) (standardCross c d) = 0)
    (radius : ℝ) (hr : 0 < radius) :
    ∃ e : ℝ, |e| < radius ∧
      phaseInflow 1 (standardCross a b) (kicked a b c d e) ≠ 0 := by
  let e := radius/2
  have he : 0 < e := half_pos hr
  have hb : |e| < radius := by rw [abs_of_pos he]; exact half_lt_self hr
  by_cases h : phaseInflow 1 (standardCross a b) (kicked a b c d e) = 0
  · refine ⟨-e,by rwa [abs_neg],?_⟩
    intro hh
    have hc := paired_current a b c d e
    dsimp only at hc
    rw [h,hh,hz] at hc
    have hp : 0 < 4/chi0^2 * e^2 * density (standardCross a b) := by
      unfold chi0
      positivity
    linarith
  · exact ⟨e,hb,h⟩

/-- The off-axis rows of the exact force after dividing out the
variation parameter. Extend to zero without dividing by zero. -/
def psiSlope (s z : ℝ) (a r : ℝ) (x y : ℂ) : ℂ :=
  -(s:ℂ)*x + (48/(chi0:ℂ)^2)*(r*a-(z:ℂ)^2*y*x)*starRingEnd ℂ y

theorem native_tilt {S : Type} (g : C19Lattice S) (q : State S) (i : S)
    (x y : ℂ) (a r z : ℝ)
    (p : q.psi i = ![(z:ℂ)*x,(a:ℂ),0]) (b : q.chi i = ![(r:ℂ),(z:ℂ)*y,0])
    (G : areaResponse g q i = fun j => 24 * crossAreaField q i j)
    (H : chiSpringResponse g q i = 0) :
    psiAcceleration g q i 0 = (z:ℂ)*psiSlope (localS q i) z a r x y ∧
    chiAcceleration g q i 1 = (z:ℂ)*psiSlope
      (density (q.psi i) + radialCoefficient q i) z a r y x := by
  obtain ⟨h,k⟩ := tilt_rows g q i _ _ a r p b G H
  rw [h,k]
  simp [psiSlope]
  constructor <;> ring

theorem tilt_limit (s : ℝ → ℝ) (hs : ContinuousAt s 0) (a r : ℝ) (x y : ℂ) :
    HasDerivAt (fun z : ℝ => (z:ℂ)*psiSlope (s z) z a r x y)
      (psiSlope (s 0) 0 a r x y) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : ContinuousAt (fun z : ℝ => psiSlope (s z) z a r x y) 0 := by
    unfold psiSlope
    fun_prop
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  simp [Complex.real_smul,hn]

/-- Move the uniform Psi frequency to the rotating-frame left side,
and insert the spatial support balance in the chi row. -/
theorem rotating_tilt (a r : ℝ) (x y : ℂ) :
    let g : ℝ := 48/chi0^2
    let w : ℝ := a^2+(1+g)*r^2
    psiSlope (a^2+r^2) 0 a r x y + (w:ℂ)*x =
      (g:ℂ)*r*(r*x+a*starRingEnd ℂ y) ∧
    starRingEnd ℂ (psiSlope (-g*a^2) 0 a r y x) =
      (g:ℂ)*a*(r*x+a*starRingEnd ℂ y) := by
  have f (n : ℕ) : starRingEnd ℂ (n : ℂ) = n := map_natCast _ _
  have f1 : starRingEnd ℂ 48 = 48 := by simpa using f 48
  have f2 : starRingEnd ℂ 361 = 361 := by simpa using f 361
  norm_num [psiSlope,chi0,f1,f2]
  constructor <;> ring

theorem cayley_rows (s c t d u : ℝ) (hs : s^2 = d*u) :
    let m := 1+d*u*t^2
    let co := 1-d*u*t^2
    let si := 2*s*t
    2*(c*(co-m)+s*si) = 4*u*d*t*(1-c*t) ∧
    2*(co-m) = 4*u*(-d*t^2) ∧ co^2+si^2=m^2 := by
  dsimp
  refine ⟨?_,by ring,?_⟩
  · linear_combination 4*t*hs
  · linear_combination 4*t^2*hs

theorem tilt_polynomial (a r c d u g t x y : ℝ)
    (ht : t ≠ 0) (hd : d ≠ 0) (hn : x ≠ 0 ∨ y ≠ 0)
    (hx : d*t*(1-c*t)*x = (1+d*u*t^2)*g*r*(r*x+a*y))
    (hy : -d*t^2*y = (1+d*u*t^2)*g*a*(r*x+a*y)) :
    d*(c+g*u*(a^2*c+r^2))*t^3 - d*(1+g*u*a^2)*t^2 +
      g*(a^2*c+r^2)*t - g*a^2 = 0 := by
  apply (mul_eq_zero.mp (show d*t*_ = 0 from ?_)).resolve_left (mul_ne_zero hd ht)
  rw [← centered_determinant c d u g (a^2) (r^2) t]
  rcases hn with h|h
  · apply (mul_eq_zero.mp (show x*_ = 0 from ?_)).resolve_left h
    linear_combination (-d*t^2-g*a^2*(1+d*u*t^2))*hx + g*r*a*(1+d*u*t^2)*hy
  · apply (mul_eq_zero.mp (show y*_ = 0 from ?_)).resolve_left h
    linear_combination g*r*a*(1+d*u*t^2)*hx + (d*t*(1-c*t)-g*r^2*(1+d*u*t^2))*hy

open LeanDarkEnergy.TransportSplit

def tilted {S : Type} (tau : S → ℂ) (a r : ℝ) (x y : ℂ) (z : ℝ) : State S where
  psi i := ![tau i*((z:ℂ)*x),tau i*a,0]
  chi _ := ![(r:ℂ),(z:ℂ)*y,0]

theorem tilted_area {S : Type} (g : C19Lattice S) (i : S) (tau : S → ℂ)
    (ht : ∀ d, tau (g.neighbor i d) = quarter d * tau i)
    (a r : ℝ) (x y : ℂ) (z : ℝ) :
    let q := tilted tau a r x y z
    areaResponse g q i = (fun j => 24 * crossAreaField q i j) ∧
    chiSpringResponse g q i = 0 := by
  dsimp only
  constructor
  · funext j
    have h (d : C19Neighbor) :
        crossAreaField (tilted tau a r x y z) (g.neighbor i d) j =
          quarter d * crossAreaField (tilted tau a r x y z) i j := by
      fin_cases j <;> simp [crossAreaField,standardCross,tilted,ht]
      ring
    unfold areaResponse c19Response
    rw [← quarter_symbol,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    rw [h]
    ring
  · funext j
    simp [chiSpringResponse,c19Response,tilted]

theorem tilted_native_derivative {S : Type} (g : C19Lattice S) (i : S) (tau : S → ℂ)
    (ht : ∀ d, tau (g.neighbor i d) = quarter d * tau i) (ho : tau i = 1)
    (a r : ℝ) (x y : ℂ) (bal : a^2 + 3*(r^2-chi0^2)^5/chi0^8 = -(48/chi0^2)*a^2) :
    HasDerivAt (fun z => psiAcceleration g (tilted tau a r x y z) i 0)
      (psiSlope (a^2+r^2) 0 a r x y) 0 ∧
    HasDerivAt (fun z => chiAcceleration g (tilted tau a r x y z) i 1)
      (psiSlope (-(48/chi0^2)*a^2) 0 a r y x) 0 := by
  have h (z : ℝ) := native_tilt g (tilted tau a r x y z) i x y a r z
      (by simp [tilted,ho]) (by simp [tilted]) (tilted_area g i tau ht a r x y z).1
      (tilted_area g i tau ht a r x y z).2
  let S1 := fun z => localS (tilted tau a r x y z) i
  let S2 := fun z => density ((tilted tau a r x y z).psi i) + radialCoefficient (tilted tau a r x y z) i
  have hp : S1 0 = a^2+r^2 := by
    simp [S1,localS,density,Fin.sum_univ_succ,tilted,ho,Complex.normSq_ofReal,pow_two]
  have hc : S2 0 = -(48/chi0^2)*a^2 := by
    rw [← bal]
    simp [S2,radialCoefficient,density,Fin.sum_univ_succ,tilted,ho,Complex.normSq_ofReal,pow_two]
  constructor
  · simp_rw [fun z => (h z).1]
    rw [← hp]
    apply tilt_limit S1
    simp [S1,localS,density,Fin.sum_univ_succ,tilted,Complex.normSq_apply]
    fun_prop
  · simp_rw [fun z => (h z).2]
    rw [← hc]
    apply tilt_limit S2
    simp [S2,radialCoefficient,density,Fin.sum_univ_succ,tilted,Complex.normSq_apply]
    fun_prop

end
end LeanDarkEnergy.VectorClosure
