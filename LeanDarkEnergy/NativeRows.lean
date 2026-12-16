import LeanDarkEnergy.FiniteBudget
import LeanDarkEnergy.VectorClosure

/-! P2. Native circular line, first variation and centered harmonic rows. -/
namespace LeanDarkEnergy.NativeRows
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.MatchedGuide LeanDarkEnergy.PopulationBound LeanDarkEnergy.SlowBranch
noncomputable section
variable {S : Type}

def pairState (l : ℝ) (a r : S → ℂ) :=
  loaded (fun i => (l:ℂ)*a i) r (fun _ => 0)

def spatial (g : C19Lattice S) (a r : S → ℂ) (i : S) :=
  phaseC19Response g (fun j => r j*a j) i

theorem pair_density (l : ℝ) (a r : S → ℂ) (i : S) (hl : 2*l^2 = 1) :
    density ((pairState l a r).psi i) = Complex.normSq (a i) ∧
    density ((pairState l a r).chi i) = Complex.normSq (r i) := by
  have h := densities (fun j => (l:ℂ)*a j) r (fun _ => 0) i
  simp [pairState,h.1,h.2,map_mul,Complex.normSq_ofReal,← mul_assoc,← sq,hl]

theorem pair_area (g : C19Lattice S) (l : ℝ) (a r : S → ℂ) (i : S) :
    areaResponse g (pairState l a r) i =
      ![Complex.I*(l*spatial g a r i),l*spatial g a r i,0] := by
  unfold pairState
  rw [guide_response]
  have hz : phaseC19Response g (fun j => r j * ((l:ℂ)*a j)) i = l*spatial g a r i := by
    unfold spatial phaseC19Response
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hz]

def gain : ℝ := 2/chi0^2
def psiForce (a r G : ℂ) (s : ℝ) : ℂ :=
  -(s:ℂ)*a - (gain:ℂ)*G*starRingEnd ℂ r
def chiForce (a r G H : ℂ) (s : ℝ) : ℂ :=
  -(s:ℂ)*r - (gain:ℂ)*G*starRingEnd ℂ a - 2*H

theorem native_rows (g : C19Lattice S) (l : ℝ) (a r : S → ℂ) (i : S)
    (hl : 2*l^2 = 1) :
    let q := pairState l a r
    let p := Complex.normSq (a i)
    let b := Complex.normSq (r i)
    let G := spatial g a r i
    psiAcceleration g q i = line ((l:ℂ)*psiForce (a i) (r i) G (p+b)) ∧
    chiAcceleration g q i =
      ![0,0,chiForce (a i) (r i) G (phaseC19Response g r i) (restoring p b)] := by
  dsimp only
  obtain ⟨hp,hb⟩ := pair_density l a r i hl
  have H : chiSpringResponse g (pairState l a r) i = ![0,0,phaseC19Response g r i] := by
    unfold pairState
    rw [guide_spring,constant_response]
    simp
  constructor
  · funext j
    rw [psiAcceleration,pair_area,localS,hp,hb]
    fin_cases j <;> simp [pairState,loaded,standardCross,c3Conj,line,psiForce,gain] <;> ring
  · funext j
    rw [chiAcceleration,pair_area,H,radialCoefficient,hp,hb]
    fin_cases j <;> simp [pairState,loaded,standardCross,c3Conj,line,chiForce,restoring,gain]
    have hl' : (2:ℂ)*(l:ℂ)^2 = 1 := by exact_mod_cast hl
    have hi := Complex.I_sq
    ring_nf
    rw [hi]
    linear_combination (norm := ring) (2/(chi0:ℂ)^2*spatial g a r i*starRingEnd ℂ (a i))*hl'

def path (A : ℝ) (x : ℂ) (t : ℝ) : ℂ := A+(t:ℂ)*x
def dn (A : ℝ) (x : ℂ) (t : ℝ) : ℝ := 2*A*x.re+t*Complex.normSq x
theorem norm_path (A : ℝ) (x : ℂ) (t : ℝ) :
    Complex.normSq (path A x t) = A^2+t*dn A x t := by
  simp [path,dn,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

theorem eigen_path (g : C19Lattice S) (i : S) (A : ℝ) (x : S → ℂ)
    (t K : ℝ) (hx : phaseC19Response g x i = (K:ℂ)*x i) :
    phaseC19Response g (fun j => path A (x j) t) i = (t:ℂ)*((K:ℂ)*x i) := by
  rw [← hx]
  unfold phaseC19Response
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  unfold path
  ring

theorem product_path (g : C19Lattice S) (i : S) (A R : ℝ) (x y : S → ℂ)
    (t K : ℝ) (hx : phaseC19Response g x i = (K:ℂ)*x i)
    (hy : phaseC19Response g y i = (K:ℂ)*y i) :
    spatial g (fun j => path A (x j) t) (fun j => path R (y j) t) i =
    (t:ℂ)*((R:ℂ)*((K:ℂ)*x i)+(A:ℂ)*((K:ℂ)*y i)+(t:ℂ)*spatial g x y i) := by
  rw [← hx,← hy]
  unfold spatial phaseC19Response
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold path
  ring

/-- Exact secant for the fifth-power restoring term. -/
def sec (v w : ℝ) := 3*(v^4+v^3*w+v^2*w^2+v*w^3+w^4)/chi0^8

theorem restoring_path (A R : ℝ) (x y : ℂ) (t : ℝ) (ha : A^2=p0) (hr : R^2=b0) :
    restoring (Complex.normSq (path A x t)) (Complex.normSq (path R y t)) =
    t*(dn A x t+dn R y t*sec (b0-chi0^2+t*dn R y t) (b0-chi0^2)) := by
  rw [norm_path,norm_path,ha,hr]
  have h := matched.1
  unfold restoring at *
  unfold sec
  linear_combination h

def gSlope (A R : ℝ) (x y z : ℂ) (K t : ℝ) :=
  (R:ℂ)*((K:ℂ)*x)+(A:ℂ)*((K:ℂ)*y)+(t:ℂ)*z

def pa (A R : ℝ) (x y z : ℂ) (K t : ℝ) :=
  psiForce (path A x t) (path R y t) (gSlope A R x y z K t) (dn A x t+dn R y t)
def ca (A R : ℝ) (x y z : ℂ) (K t : ℝ) :=
  chiForce (path A x t) (path R y t) (gSlope A R x y z K t) (K*y)
    (dn A x t+dn R y t*sec (b0-chi0^2+t*dn R y t) (b0-chi0^2))

theorem factor_native (g : C19Lattice S) (i : S) (l A R K : ℝ) (x y : S → ℂ)
    (hl : 2*l^2=1) (ha : A^2=p0) (hr : R^2=b0)
    (hx : phaseC19Response g x i = (K:ℂ)*x i)
    (hy : phaseC19Response g y i = (K:ℂ)*y i) (t : ℝ) :
    let a := fun j => path A (x j) t
    let r := fun j => path R (y j) t
    let q := pairState l a r
    let z := spatial g x y i
    psiAcceleration g q i 0 + (omegaSq:ℂ)*q.psi i 0 =
      (l:ℂ)*((t:ℂ)*pa A R (x i) (y i) z K t) ∧
    chiAcceleration g q i 2 = (t:ℂ)*ca A R (x i) (y i) z K t := by
  dsimp only
  have h := native_rows g l (fun j => path A (x j) t) (fun j => path R (y j) t) i hl
  dsimp only at h
  rw [h.1,h.2,product_path g i A R x y t K hx hy,eigen_path g i R y t K hy,
      restoring_path A R _ _ t ha hr,norm_path,norm_path,ha,hr]
  simp [pairState,loaded,line,pa,ca,gSlope,psiForce,chiForce,omegaSq]
  constructor <;> ring

theorem tangent_limit (F : ℝ → ℂ) (hc : ContinuousAt F 0) :
    HasDerivAt (fun t : ℝ => (t:ℂ)*F t) (F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : z ≠ 0 := hz
  simp [Complex.real_smul,hn]

theorem native_limits (A R : ℝ) (x y z : ℂ) (K : ℝ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)*pa A R x y z K t) (pa A R x y z K 0) 0 ∧
    HasDerivAt (fun t : ℝ => (t:ℂ)*ca A R x y z K t) (ca A R x y z K 0) 0 := by
  refine ⟨tangent_limit (pa A R x y z K) ?_,tangent_limit (ca A R x y z K) ?_⟩
  · unfold pa psiForce path dn gSlope
    fun_prop
  · unfold ca chiForce path dn gSlope sec
    fun_prop

theorem radial_sec : sec (b0-chi0^2) (b0-chi0^2) = 80/27 := by
  norm_num [sec,b0,chi0]

def quad (x y : ℝ) := (x:ℂ)+Complex.I*(y:ℂ)

theorem force_components (A R X Y U V K : ℝ) (z : ℂ) :
    let f := pa A R (quad X U) (quad Y V) z K 0
    let h := ca A R (quad X U) (quad Y V) z K 0
    f.re = -2*A*(A*X+R*Y)-gain*R*K*(R*X+A*Y) ∧
    h.re = -2*R*(A*X+(80/27)*R*Y)-gain*A*K*(R*X+A*Y)-2*K*Y ∧
    f.im = -gain*R*K*(R*U+A*V) ∧
    h.im = -gain*A*K*(R*U+A*V)-2*K*V := by
  simp [pa,ca,psiForce,chiForce,quad,path,dn,gSlope,radial_sec,
    Complex.mul_re,Complex.mul_im]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem centered_harmonic (a t c s X U : ℝ) :
    c*(X*Real.cos (a+t) - 2*X*Real.cos a + X*Real.cos (a-t)) +
      s*(U*Real.sin (a+t) - U*Real.sin (a-t)) =
      (2*c*(Real.cos t-1)*X + 2*s*Real.sin t*U)*Real.cos a ∧
    c*(U*Real.sin (a+t) - 2*U*Real.sin a + U*Real.sin (a-t)) -
      s*(X*Real.cos (a+t) - X*Real.cos (a-t)) =
      (2*c*(Real.cos t-1)*U + 2*s*Real.sin t*X)*Real.sin a := by
  rw [Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub]
  constructor <;> ring

theorem centered_gyro (u K y s t G : ℝ) (hu : 0 < u)
    (hs : s^2 = 4*u*omegaSq*(1-u*omegaSq))
    (ht : Real.cos t = 1-2*u*K*y) (hg : 2*u*G = s*Real.sin t) :
    G^2 = K*gyro u K y := by
  have h : Real.sin t ^ 2 = 1-(1-2*u*K*y)^2 := by
    rw [← ht]
    linarith [Real.sin_sq_add_cos_sq t]
  have hi := congrArg (fun z : ℝ => z^2) hg
  change (2*u*G)^2 = (s*Real.sin t)^2 at hi
  rw [mul_pow s,hs,h] at hi
  unfold gyro
  apply (mul_left_cancel₀ (show (4:ℝ)*u^2 ≠ 0 by positivity))
  linear_combination hi

set_option maxHeartbeats 1200000 in
theorem four_rows (A R X Y U V K u y G : ℝ) (z : ℂ)
    (ha : A^2 = p0) (hr : R^2 = b0) (hk : 0 < K) :
    let f := pa A R (quad X U) (quad Y V) z K 0
    let h := ca A R (quad X U) (quad Y V) z K 0
    let c := 1-2*omegaSq*u
    (-c*K*y*X+G*U=f.re ∧ -K*y*Y=h.re ∧
      -c*K*y*U+G*X=f.im ∧ -K*y*V=h.im) ↔
    modeRows (aa u K y) (2*A*R*(1+K/chi0^2)) (dd K y)
      (xx u y) (2*A*R/chi0^2) (yy y) G K X Y U V := by
  obtain ⟨p,q,r,s⟩ := force_components A R X Y U V K z
  dsimp only
  rw [p,q,r,s]
  unfold modeRows aa dd xx yy gain
  rw [← ha, ← hr]
  constructor
  · rintro ⟨a,b,d,e⟩
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination a
    · linear_combination b
    · linear_combination d
    · apply (mul_eq_zero.mp (show K*_ = 0 from ?_)).resolve_left hk.ne'
      linear_combination e
  · rintro ⟨a,b,d,e⟩
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination a
    · linear_combination b
    · linear_combination d
    · linear_combination K*e

/-- Existence of a slow solution stated directly on the native derivative
coefficients. The second-order spatial remainder z is arbitrary. -/
theorem native_slow (u K : ℝ) (hu : tested u) (hk : 0 < K) (ht : K ≤ 1) :
    let A := Real.sqrt p0
    let R := Real.sqrt b0
    let c := 1-2*omegaSq*u
    ∃ y G X Y U V : ℝ, y ∈ Set.Ioo (7/100) (8/100) ∧
      0 < u*K*y ∧ u*K*y < 1 ∧ G^2 = K*gyro u K y ∧ Y ≠ 0 ∧
      ∀ z : ℂ,
        let f := pa A R (quad X U) (quad Y V) z K 0
        let h := ca A R (quad X U) (quad Y V) z K 0
        (-c*K*y*X+G*U=f.re ∧ -K*y*Y=h.re ∧ -c*K*y*U+G*X=f.im ∧ -K*y*V=h.im) := by
  obtain ⟨y,G,X,Y,U,V,hy,h1,h2,hg,hn,rows⟩ := slow_chi_mode u K hu hk ht
  have hp : 0 ≤ p0 := by norm_num [p0,chi0]
  have hb : 0 ≤ b0 := by norm_num [b0,chi0]
  rw [Real.sqrt_mul hp, ← mul_assoc 2 (Real.sqrt p0) (Real.sqrt b0)] at rows
  refine ⟨y,G,X,Y,U,V,hy,h1,h2,hg,hn,?_⟩
  intro z
  exact (four_rows _ _ X Y U V K u y G z (Real.sq_sqrt hp) (Real.sq_sqrt hb) hk).mpr rows

end
end LeanDarkEnergy.NativeRows
