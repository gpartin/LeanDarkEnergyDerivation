import LeanDarkEnergy.TransportEnergy
import LeanDarkEnergy.PresentState

/-! P1.3-4. Individual bonds, parity mixing and the reduced tilt test. -/
namespace LeanDarkEnergy.FaceSelection
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.SpectralAudit
noncomputable section

def silentPair (x y : ℝ) : Prop :=
  Real.sin (x+y) = 0 ∧ Real.sin (x-y) = 0

theorem pair_products (x y : ℝ) :
    silentPair x y ↔ Real.sin x * Real.cos y = 0 ∧ Real.cos x * Real.sin y = 0 := by
  unfold silentPair
  rw [Real.sin_add, Real.sin_sub]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem carrier_current (w k : ℝ) (v : C3) :
    phaseInflow w v (fun j => ((Real.cos k : ℂ) + (Real.sin k : ℂ)*Complex.I)*v j) =
    2*w/chi0^2 * (Real.sin k * density v) := by
  rw [← rotor_link v (Real.cos k) (Real.sin k)]
  rfl

/-- Relabel a flowing face as x. Even two pairs of diagonal planes suffice. -/
theorem flowing_axis (x y z : ℝ) (hx : Real.sin x ≠ 0)
    (hy : silentPair x y) (hz : silentPair x z) :
    Real.cos x = 0 ∧ Real.cos y = 0 ∧ Real.cos z = 0 := by
  obtain ⟨h,k⟩ := (pair_products x y).mp hy
  have cy := (mul_eq_zero.mp h).resolve_left hx
  have sy : Real.sin y ≠ 0 := by
    intro h0
    have := Real.sin_sq_add_cos_sq y
    rw [cy,h0] at this
    norm_num at this
  exact ⟨(mul_eq_zero.mp k).resolve_right sy,cy,
    (mul_eq_zero.mp ((pair_products x z).mp hz).1).resolve_left hx⟩

theorem silent_classification (x y z : ℝ)
    (a : silentPair x y) (b : silentPair x z) :
    (Real.sin x = 0 ∧ Real.sin y = 0 ∧ Real.sin z = 0) ∨
    (Real.cos x = 0 ∧ Real.cos y = 0 ∧ Real.cos z = 0) := by
  by_cases hx : Real.sin x = 0
  · have cx : Real.cos x ≠ 0 := by
      intro h
      have := Real.sin_sq_add_cos_sq x
      rw [hx,h] at this
      norm_num at this
    exact Or.inl ⟨hx, (mul_eq_zero.mp ((pair_products x y).mp a).2).resolve_left cx,
      (mul_eq_zero.mp ((pair_products x z).mp b).2).resolve_left cx⟩
  · exact Or.inr (flowing_axis x y z hx a b)

theorem quarter_converse (x y : ℝ) (hx : Real.cos x = 0) (hy : Real.cos y = 0) :
    silentPair x y := by
  simp [pair_products,hx,hy]

theorem forced_symbol (x y z : ℝ) (hx : Real.sin x ≠ 0)
    (hy : silentPair x y) (hz : silentPair x z) :
    faceSymbol x y z = 12 ∧ edgeSymbol x y z = 12 ∧ c19Symbol x y z = 24 := by
  obtain ⟨h,k,l⟩ := flowing_axis x y z hx hy hz
  norm_num [c19Symbol,faceSymbol,edgeSymbol,h,k,l]

/-- A perturbation along i times the source area works even if the
unperturbed edge pairing is zero. -/
theorem edge_variation (a b : C3) (e : ℝ) :
    phaseInflow 1 a (fun j => b j + (e:ℂ)*Complex.I*a j) =
    phaseInflow 1 a b + 2/chi0^2 * (e*density a) := by
  have h : imagPair a (fun j => b j + (e:ℂ)*Complex.I*a j) =
      imagPair a b + e*density a := by
    unfold imagPair density
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
    ring
  rw [phaseInflow,h,phaseInflow]
  ring

theorem silent_edge_opens (a b : C3) (e : ℝ) (he : e ≠ 0)
    (ha : 0 < density a) (h : phaseInflow 1 a b = 0) :
    phaseInflow 1 a (fun j => b j + (e:ℂ)*Complex.I*a j) ≠ 0 := by
  rw [edge_variation,h,zero_add]
  exact mul_ne_zero (by norm_num [chi0]) (mul_ne_zero he ha.ne')

/-- At uniform chi this area perturbation is a native Psi perturbation. -/
theorem native_kick (c a b : C3) (e : ℝ) :
    standardCross c (fun j => b j + (e:ℂ)*Complex.I*a j) =
    (fun j => standardCross c b j + (e:ℂ)*Complex.I*standardCross c a j) := by
  funext j
  fin_cases j <;> simp [standardCross] <;> ring

variable {S : Type}

def mixed (A R : ℂ) (h : S → ℂ) : State S where
  psi _ := ![A,0,0]
  chi i := ![h i,0,R]

theorem mixed_area (g : C19Lattice S) (A R : ℂ) (h : S → ℂ) (i : S) :
    areaResponse g (mixed A R h) i = 0 := by
  funext j
  fin_cases j <;> simp [areaResponse,c19Response,crossAreaField,standardCross,mixed]

/-- A site initially outside the disturbance has no local or area
contribution along component zero. Its first response is all spring. -/
theorem native_leak (g : C19Lattice S) (A R : ℂ) (h : S → ℂ) (i : S) (hi : h i = 0) :
    chiAcceleration g (mixed A R h) i 0 =
      2 * ∑ d : C19Neighbor, (c19Weight d : ℂ) * h (g.neighbor i d) := by
  rw [chiAcceleration,mixed_area]
  simp [standardCross,chiSpringResponse,c19Response,mixed,hi,Finset.sum_neg_distrib]

/-- The center and all 12 edge sites are on the same checkerboard
parity. All six faces have opposite parity. -/
theorem parity_offsets (d : C19Neighbor) :
    (c19Coord 0 d + c19Coord 1 d + c19Coord 2 d) % 2 =
      if d.val < 6 then 1 else 0 := by
  revert d
  decide

theorem parity_leak (g : C19Lattice S) (A R e : ℂ) (h : S → ℂ) (i : S)
    (hi : h i = 0) (patch : ∀ d : C19Neighbor,
      h (g.neighbor i d) = if d.val < 6 then e else 0) :
    chiAcceleration g (mixed A R h) i 0 = 24*e := by
  rw [native_leak g A R h i hi]
  simp_rw [patch]
  norm_num [Fin.sum_univ_succ,c19Weight]
  ring

theorem parity_not_closed (g : C19Lattice S) (A R e : ℂ) (h : S → ℂ) (i : S)
    (hi : h i = 0) (patch : ∀ d : C19Neighbor,
      h (g.neighbor i d) = if d.val < 6 then e else 0)
    (dt : ℝ) (ht : dt ≠ 0) (he : e ≠ 0) :
    2*(mixed A R h).chi i 0 - (mixed A R h).chi i 0 +
      (dt : ℂ)^2 * chiAcceleration g (mixed A R h) i 0 ≠ 0 := by
  rw [parity_leak g A R e h i hi patch]
  simp [mixed,hi,ht,he]

/-- The reduced continuous tilt discriminant is negative over an interval
of supported densities, not just at a single loading. -/
theorem tilt_range (p b : ℝ) (hp : 0 < p) (hb : 0 ≤ b) (ratio : b ≤ 10*p) :
    tiltDiscriminant (48/chi0^2) p b < 0 := by
  let g := 48/chi0^2
  let s := p + (1+g)*b
  have hg : 0 < g := by norm_num [g,chi0]
  have hs : 0 < s := by unfold s; positivity
  let l := g*(p+b)/s
  let c := -2*g*p/s
  have hl : 0 ≤ l := by unfold l; positivity
  have hu : l ≤ 1/7 := by
    apply (div_le_iff₀ hs).mpr
    unfold s g chi0
    linarith
  have hc : c ≤ -1/50 := by
    apply (div_le_iff₀ hs).mpr
    unfold s g chi0
    linarith
  change 4*l^2 - 4*l^3 + 32*c - 27*c^2 - 36*l*c < 0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (show c ≤ 0 by linarith),
    pow_nonneg hl 3, sq_nonneg c, mul_nonneg hl (sub_nonneg.mpr hu)]

def oddSites (e : ℂ) (i : IntegerCubicSite) : ℂ :=
  if (i 0 + i 1 + i 2) % 2 = 1 then e else 0

theorem checkerboard_witness (A R e : ℂ) (dt : ℝ) (ht : dt ≠ 0) (he : e ≠ 0) :
    let q := mixed A R (oddSites e)
    2*q.chi 0 0 - q.chi 0 0 +
      (dt : ℂ)^2 * chiAcceleration integerC19Geometry q 0 0 ≠ 0 := by
  apply parity_not_closed integerC19Geometry A R e (oddSites e) 0
    (by simp [oddSites]) _ dt ht he
  intro d
  simp [oddSites,integerC19Geometry,integerC19Neighbor,parity_offsets]

/-- Single common Psi Bloch factor and spatially constant chi.
    These are the exact two off-axis force rows at a unit phase origin. -/
theorem tilt_rows (g : C19Lattice S) (q : State S) (i : S)
    (x y : ℂ) (a r : ℝ)
    (p : q.psi i = ![x,(a:ℂ),0]) (b : q.chi i = ![(r:ℂ),y,0])
    (G : areaResponse g q i = fun j => 24 * crossAreaField q i j)
    (H : chiSpringResponse g q i = 0) :
    psiAcceleration g q i 0 = -(localS q i : ℂ)*x +
      (48/(chi0:ℂ)^2)*(r*a-y*x)*starRingEnd ℂ y ∧
    chiAcceleration g q i 1 =
      -((density (q.psi i) + radialCoefficient q i : ℝ):ℂ)*y +
      (48/(chi0:ℂ)^2)*(r*a-y*x)*starRingEnd ℂ x := by
  simp [psiAcceleration,chiAcceleration,G,H,crossAreaField,p,b,standardCross,c3Conj]
  constructor <;> ring

def disc (a b c d : ℝ) : ℝ :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

theorem real_split (a x y z : ℝ) :
    0 ≤ disc a (-a*(x+y+z)) (a*(x*y+y*z+z*x)) (-a*x*y*z) := by
  have h : disc a (-a*(x+y+z)) (a*(x*y+y*z+z*x)) (-a*x*y*z) =
      (a^2*(x-y)*(y-z)*(z-x))^2 := by unfold disc; ring
  rw [h]
  exact sq_nonneg _

/-- Cayley parameter tan(theta/2) = sin(alpha) t. Write c = cos(alpha),
    d = 4 Omega^2 (1 - dt^2 Omega^2/4), u = dt^2/4.
    Clear the common denominator 1 + d u t^2 in the two tilt rows. -/
theorem centered_determinant (c d u g p b t : ℝ) :
    let X := d*t*(1-c*t)
    let Y := -d*t^2
    let m := 1+d*u*t^2
    (X-g*b*m)*(Y-g*p*m) - g^2*p*b*m^2 =
      d*t*(d*(c+g*u*(p*c+b))*t^3 - d*(1+g*u*p)*t^2 + g*(p*c+b)*t - g*p) := by
  dsimp
  ring

def centeredDisc (dt : ℝ) : ℝ :=
  let g := 48/chi0^2
  let p := (32/81)*chi0^2/(1+g)
  let b := chi0^2/3
  let w := p+(1+g)*b
  let c := 1-w*dt^2/2
  let u := dt^2/4
  let d := 4*w*(1-w*u)
  disc (d*(c+g*u*(p*c+b))) (-d*(1+g*u*p)) (g*(p*c+b)) (-g*p)

set_option maxHeartbeats 1200000 in
theorem centered_negative :
    centeredDisc (1/64) < 0 ∧ centeredDisc (1/128) < 0 ∧ centeredDisc (1/256) < 0 := by
  norm_num [centeredDisc,disc,chi0]

theorem supported_tilt (r : ℝ) (h : r^2 ≤ chi0^2/2) :
    tiltDiscriminant (48/chi0^2) (LeanDarkEnergy.BalancedCarrier.spatialPopulation r 24)
      (r^2) < 0 := by
  have hh : (chi0^2/2)^5 ≤ (chi0^2-r^2)^5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 5
  apply tilt_range _ _ _ (sq_nonneg r)
  all_goals
    unfold LeanDarkEnergy.BalancedCarrier.spatialPopulation LeanDarkEnergy.BalancedCarrier.spatialFactor
    norm_num [chi0] at *
    linarith

end
end LeanDarkEnergy.FaceSelection
