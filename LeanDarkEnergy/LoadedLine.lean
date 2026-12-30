import LeanDarkEnergy.CircularSector

/-! Nonuniform loaded circular carrier. These are preparation conditions
on one pair of layers only. No alignment is enforced on subsequent layers. -/
namespace LeanDarkEnergy.Station.CircularSector
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.Line LeanDarkEnergy.SpatialRelease
noncomputable section
set_option maxHeartbeats 1500000

def lack (q : Amplitudes) (i : ℤ) := (361 - density ((fields q).chi i)) / 361
def shape (u : ℝ) := u - 3*u^5

theorem loadIdentity (q : Amplitudes) (i : ℤ) :
    loadTerm (fields q) i = localS (fields q) i - 361 + 361 * shape (lack q i) := by
  unfold loadTerm localS shape lack radialCoefficient chi0
  ring

private def slope5 (u v : ℝ) := u^4+u^3*v+u^2*v^2+u*v^3+v^4

private theorem slopeMono {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ua : u ≤ a) (vb : v ≤ b) : slope5 u v ≤ slope5 a b := by
  unfold slope5
  have ha := hu.trans ua
  gcongr

theorem slopeSwitch {u v : ℝ} (hu : 0 ≤ u) (uv : u < v) :
    (v ≤ 1/2 → shape u < shape v) ∧ (3/5 ≤ u → shape v < shape u) := by
  have diff : shape v - shape u = (v-u)*(1-3*slope5 u v) := by
    unfold shape slope5
    ring
  constructor
  · intro h
    have a := slopeMono hu (hu.trans uv.le) (uv.le.trans h) h
    have b : slope5 (1/2) (1/2) = 5/16 := by norm_num [slope5]
    exact sub_pos.mp (diff.symm ▸ (show 0 < (v-u)*(1-3*slope5 u v) from
      mul_pos (sub_pos.mpr uv) (by linarith)))
  · intro h
    have a := slopeMono (by norm_num) (by norm_num) h (h.trans uv.le)
    have b : slope5 (3/5) (3/5) = 81/125 := by norm_num [slope5]
    exact sub_neg.mp (diff.symm ▸ (show (v-u)*(1-3*slope5 u v) < 0 from
      mul_neg_of_pos_of_neg (sub_pos.mpr uv) (by linarith)))

def inPhase (dt c L : ℝ) (q : Amplitudes) (i : ℤ) :=
  2-c-dt^2*(loadTerm (fields q) i + 2*L)

structure Prepared (dt c s h L S : ℝ) (o q : Amplitudes) (i : ℤ) : Prop where
  area : bond (det q) i = 0
  wave : bond q.z i = (L:ℂ)*q.z i
  oldZ : o.z i = ((c:ℂ)+Complex.I*s)*q.z i
  oldA : o.a i = q.a i
  oldB : o.b i = (1-Complex.I*h)*q.b i
  total : localS (fields q) i = S
  light : q.z i ≠ 0
  beat : q.b i * star (q.a i) ≠ 0
  realPart : 0 < inPhase dt c L q i

def reading (dt : ℝ) (o q : Amplitudes) (i : ℤ) :=
  sample axial i (fields o) (fields q) (push axial dt (fields o) (fields q))

variable {dt c s h L S : ℝ} {o q : Amplitudes} {i j : ℤ}

theorem phases (p : Prepared dt c s h L S o q i) (base : 0 < 1-dt^2*S) :
    (reading dt o q i).line = Real.arctan (s / inPhase dt c L q i) ∧
      (reading dt o q i).clock = Real.arctan (h / (1-dt^2*S)) := by
  let B := 1-dt^2*S
  let A := inPhase dt c L q i
  have z : (next dt o q).z i = ((A:ℂ)-Complex.I*s)*q.z i := by
    simp only [next,advance,p.oldZ,p.area,p.wave,A,inPhase]
    push_cast
    ring
  have a : (next dt o q).a i = (B:ℂ)*q.a i := by
    simp only [next,advance,p.oldA,p.area,p.total,B]
    push_cast
    ring
  have b : (next dt o q).b i = ((B:ℂ)+Complex.I*h)*q.b i := by
    simp only [next,advance,p.oldB,p.area,p.total,B]
    push_cast
    ring
  have prod : star ((next dt o q).z i) * q.z i =
      (Complex.normSq (q.z i) : ℂ) * ((A:ℂ)+Complex.I*s) := by
    rw [z,star_mul,star_sub,star_mul,Complex.star_def,
      Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal,Complex.normSq_eq_conj_mul_self]
    ring
  have clk : star (q.b i * star (q.a i)) * ((next dt o q).b i * star ((next dt o q).a i)) =
      ((Complex.normSq (q.b i * star (q.a i))*B : ℝ) : ℂ) * ((B:ℂ)+Complex.I*h) := by
    rw [a,b,star_mul (B:ℂ),Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self]
    ring
  have ang (r t : ℝ) (pr : 0 < r) :
      ((r:ℂ)+Complex.I*t).arg = Real.arctan (t/r) := by
    rw [phaseSlope _ (by simpa)]
    simp
  rw [reading,closed]
  simp only [sample,fields,(readout _ _).1,(readout _ _).2,delta]
  rw [prod,clk,Complex.arg_ofReal_mul (Complex.normSq_pos.mpr p.light) _,
    Complex.arg_ofReal_mul (mul_pos (Complex.normSq_pos.mpr p.beat) base) _,
    ang _ _ p.realPart,ang _ _ base]
  exact ⟨rfl,rfl⟩

theorem phaseLaw (p : Prepared dt c s h L S o q i) (base : 0 < 1-dt^2*S) :
    frequency (reading dt o q i) =
      Real.arctan (s / inPhase dt c L q i) / Real.arctan (h / (1-dt^2*S)) := by
  rw [frequency,(phases p base).1,(phases p base).2]

/-- Within the fixed-total family, the density dependence switches sign.
The two bounds are sufficient bands, not fitted transition points. -/
theorem frequencySwitch (p : Prepared dt c s h L S o q i) (r : Prepared dt c s h L S o q j)
    (base : 0 < 1-dt^2*S) (step : 0 < dt) (light : 0 < s) (clock : 0 < h)
    (u : 0 ≤ lack q i) (v : lack q i < lack q j) :
    (lack q j ≤ 1/2 → frequency (reading dt o q i) < frequency (reading dt o q j)) ∧
    (3/5 ≤ lack q i → frequency (reading dt o q j) < frequency (reading dt o q i)) := by
  rw [phaseLaw p base,phaseLaw r base]
  have cp := Real.arctan_pos.mpr (div_pos clock base)
  have order {m n : ℤ} (a : Prepared dt c s h L S o q m)
      (b : Prepared dt c s h L S o q n) (lt : shape (lack q m) < shape (lack q n)) :
      Real.arctan (s / inPhase dt c L q m) / Real.arctan (h / (1-dt^2*S)) <
      Real.arctan (s / inPhase dt c L q n) / Real.arctan (h / (1-dt^2*S)) := by
    apply (div_lt_div_iff_of_pos_right cp).mpr
    apply Real.arctan_strictMono
    apply div_lt_div_of_pos_left light b.realPart
    rw [inPhase,inPhase,loadIdentity,loadIdentity,a.total,b.total]
    linarith only [mul_lt_mul_of_pos_left lt (pow_pos step 2)]
  exact ⟨fun x => order p r ((slopeSwitch u v).1 x),fun x => order r p ((slopeSwitch u v).2 x)⟩

end
end LeanDarkEnergy.Station.CircularSector
