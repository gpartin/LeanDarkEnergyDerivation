import LeanDarkEnergy.PulseConclusion

namespace LeanDarkEnergy.Station.CircularSector.Pulse.RedTeam
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

/- Diagnostic audit of V405-REMOTE-20261216. Test whether the prior
fixed-target fit distinguishes 6/19 from other targets. Require the
original Realization, both measured ages and unmodified detector records.
Change only p in world p. No replay, adjusted laws or supplied readings.
A counterexample to selection leaves the existence theorem intact. -/
open MeasureTheory

theorem zeroSpan {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 0.1) :
    span 0 a b = Real.log ((1-a)/(1-b)) := by
  have q : ∀ t ∈ Icc a b, weight 0 t = (1-t)⁻¹ := by
    intro t ht
    have w : 0 < 1 - t := by linarith [ht.2]
    rw [exactWeight (by constructor <;> norm_num) ⟨ha.trans ht.1, ht.2.trans hb⟩]
    have e : (1-t)/den 0 t = ((1-t)⁻¹)^2 := by
      simp only [den,sub_zero,one_mul,zero_add]
      field_simp
    rw [e,Real.sqrt_sq (by positivity)]
  rw [span, intervalIntegral.integral_congr (f:=weight 0)
    (g:=fun t : ℝ => (1-t)⁻¹) (by rw [uIcc_of_le ab]; exact q),
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) 1]
  exact integral_inv_of_pos (by linarith) (by linarith)

theorem lowLoss : loss (1/16) 2 < 1/20 := by
  have a : 0 < amp := by norm_num [amp,deltaW]
  have b := (bounds (p:=1/16) (by constructor <;> norm_num)).2.2.2.2.1
  have e := phaseDiff a b.le
  have s : amp*(boost (1/16) 2-amp)/(amp*boost (1/16) 2+amp^2) < 39/1000 := by
    norm_num [amp,deltaW,boost,drag]
  have q := (Real.arctan_strictMono s).trans_le
    (Real.arctan_le_self (by norm_num : (0:ℝ) ≤ 39/1000))
  rw [loss,sub_lt_comm,lt_div_iff₀ (by rw [base]; positivity)]
  linarith only [Real.pi_gt_d2,base,e,q]

theorem leftGap {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) :
    0 < gap (loss (1/16) 2) (loss (1/16) 4) 1 1 m := by
  let x := loss (1/16) 2
  let y := loss (1/16) 4
  obtain ⟨hx,hxy,hy⟩ : 0 < x ∧ x < y ∧ y ≤ 0.1 :=
    colors (by constructor <;> norm_num)
  have a : 0 < 1-x := by linarith
  have b : 0 < 1-y := by linarith
  have z : span 0 x y < span 0 0 x := by
    rw [zeroSpan hx.le hxy.le hy, zeroSpan le_rfl hx.le (hxy.le.trans hy),sub_zero]
    apply Real.log_lt_log (by positivity)
    rw [div_lt_div_iff₀ b a]
    have c : x < 1/20 := lowLoss
    have d : 20*(y-x) ≤ 19*x := rateEnds.2
    nlinarith only [d,mul_lt_mul_of_pos_left c hx]
  simp only [gap,one_mul,sub_pos]
  rcases hm.1.eq_or_lt with h | h
  · rw [← h]; exact z
  have t := separation (m:=0) ⟨le_rfl,zero_le_one⟩ hm h hx hxy hy
  have k := positive hm le_rfl hx (hxy.le.trans hy)
  apply lt_of_mul_lt_mul_left _ (positive (m:=0) ⟨le_rfl,zero_le_one⟩ le_rfl hx
    (hxy.le.trans hy)).le
  exact t.trans (by rw [mul_comm (span m 0 x)]; exact mul_lt_mul_of_pos_right z k)

theorem rightGap {m : ℝ} (hm : m ∈ Icc (0:ℝ) (1/3)) :
    gap (loss (1/3) 2) (loss (1/3) 4) 1 1 m < 0 := by
  obtain ⟨x,y,z⟩ := colors (p:=1/3) (by constructor <;> norm_num)
  obtain ⟨a,b⟩ := splitAge hm x y z
  have w := (reciprocal (m:=m) ⟨hm.1,by linarith [hm.2]⟩ ⟨x.le,y.le.trans z⟩).1
  unfold gap
  linarith only [a,b,mul_le_mul_of_nonneg_right rateEnds.1 w.le]

section
attribute [local irreducible] weight den span gap fitsBoth loss boost

theorem targetLoad {m : ℝ} (hm : m ∈ Icc (0:ℝ) (1/3)) :
    ∃ p ∈ domain, ∀ d : ℝ, 0 < d → gap (loss p 2) (loss p 4) d d (m) = 0 := by
  have cont (n : ℕ) (hn : n = 2 ∨ n = 4) : ContinuousOn (fun p => loss p n) domain := by
    have bn : Continuous (fun p => boost p n) := by unfold boost drag; fun_prop
    have pos (p) (hp : p ∈ domain) : boost p n ≠ 0 := by
      obtain ⟨_,_,_,h,u,v,_⟩ := bounds hp
      rcases hn with rfl|rfl <;> linarith
    unfold loss
    exact continuousOn_const.sub ((Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.div bn.continuousOn pos)).div_const (phase amp))
  let G := fun p => gap (loss p 2) (loss p 4) 1 1 (m)
  have a := cont 2 (Or.inl rfl)
  have b := cont 4 (Or.inr rfl)
  have cg : ContinuousOn (fun p => -G p) domain := by
    have r : ContinuousOn (fun p => span (m) 0 (loss p 2)) domain :=
      (spanEndpoints _).comp_continuousOn (continuousOn_const.prodMk a)
    have t : ContinuousOn (fun p => span (m) (loss p 2) (loss p 4)) domain :=
      (spanEndpoints _).comp_continuousOn (a.prodMk b)
    unfold G gap
    exact ((continuousOn_const.mul r).sub (continuousOn_const.mul t)).neg
  have l : 0 < G (1/16) := leftGap ⟨hm.1,by linarith [hm.2]⟩
  have r : G (1/3) < 0 := rightGap hm
  obtain ⟨p,h,e⟩ := intermediate_value_Icc (by norm_num : (1/16:ℝ) ≤ 1/3) cg
    (show (0:ℝ) ∈ Icc (-G (1/16)) (-G (1/3)) from ⟨neg_nonpos.mpr l.le,neg_nonneg.mpr r.le⟩)
  refine ⟨p,h,fun d _ => ?_⟩
  have eq := neg_eq_zero.mp e
  unfold G gap at eq
  unfold gap
  linear_combination d*eq
end

def fitAt (mTarget : ℝ) (r n f : Sample) (d e : ℝ) :=
  let x := deficit r n
  let y := deficit r f
  valid r ∧ valid n ∧ valid f ∧
  0 < redshift r n ∧ redshift r n < redshift r f ∧
  0 < x ∧ x < y ∧ y ≤ 0.1 ∧ 0 < d ∧ 0 < e ∧
  (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
  ∃ H, fitsBoth x y d e (mTarget) H ∧
    ∀ m G, m ∈ Icc (0:ℝ) 1 → fitsBoth x y d e m G →
      m = mTarget ∧ 1-m = (1-mTarget)

theorem compareTarget {mTarget : ℝ} (hm : mTarget ∈ Icc (0:ℝ) (1/3)) {r n f : Sample} {d e : ℝ}
    (vr : valid r) (vn : valid n) (vf : valid f)
    (x : 0 < deficit r n) (y : deficit r n < deficit r f)
    (band : deficit r f ≤ 0.1) (a : 0 < d) (b : 0 < e)
    (c : gap (deficit r n) (deficit r f) d e (mTarget) = 0) :
    fitAt mTarget r n f d e := by
  have pr : 0 < frequency r := div_pos vr.2.1 vr.1
  have pn : 0 < frequency n := div_pos vn.2.1 vn.1
  have pf : 0 < frequency f := div_pos vf.2.1 vf.1
  have rn := (div_lt_one pr).mp (sub_pos.mp x)
  have fn : frequency f < frequency n := by
    apply (div_lt_div_iff_of_pos_right pr).mp
    exact (sub_lt_sub_iff_left (1:ℝ)).mp y
  obtain ⟨ac,H,h,u⟩ := (oneCondition hm
    x y band a b).mp c
  refine ⟨vr,vn,vf,sub_pos.mpr ((one_lt_div pn).mpr rn),
    sub_lt_sub_right (div_lt_div_of_pos_left pr pf fn) _,x,y,band,a,b,ac,H,h,?_⟩
  intro m G i fit
  have s := u m G i fit
  exact ⟨s,by rw [s]⟩

def inferenceAt (mTarget : ℝ) (P : Block) :=
  fitAt mTarget (nowAt P 64) (nowAt P 34) (nowAt P 4) (age P 34 64) (age P 4 34)

theorem compatibleAt {mTarget : ℝ} (hm : mTarget ∈ Icc (0:ℝ) (1/3)) {p : ℝ} (hp : p ∈ domain)
    (g : ∀ d : ℝ, 0 < d → gap (loss p 2) (loss p 4) d d (mTarget) = 0) :
    inferenceAt mTarget (world p) := by
  obtain ⟨r,n,f,x,y⟩ := readings hp
  obtain ⟨_,_,e,d⟩ := timing hp
  obtain ⟨u,v,b⟩ := colors hp
  apply compareTarget hm r n f
  · rwa [x]
  · rwa [x,y]
  · rwa [y]
  · rw [d]; positivity
  · rw [e]; positivity
  · rw [x,y,d,e]
    exact g _ (by positivity)


theorem prepared {p : ℝ} (hp : p ∈ domain) : Realization (world p) p := by
  obtain ⟨d,e,_⟩ := timing hp
  exact ⟨free _,fun _ _ => curl _ _,farTrip hp,nearTrip hp,reference hp,
    sameLine hp,recoverAlong (farTrip hp),recoverAlong (nearTrip hp),signTest hp,
    synced p,d,e,excess hp⟩

/-- Includes the original remote preparation, clock, redshifts and rate ordering.
For each target one may choose a different initial material amplitude. -/
theorem anyTarget (m : ℝ) (hm : m ∈ Icc (0:ℝ) (1/3)) :
    ∃ p ∈ domain, Realization (world p) p ∧ inferenceAt m (world p) := by
  obtain ⟨p,h,g⟩ := targetLoad hm
  exact ⟨p,h,prepared h,compatibleAt hm h g⟩

theorem originalPredicate (P : Block) : inferenceAt (6/19) P ↔ inference P := by
  unfold inferenceAt inference fitAt comparison
  rw [show (1:ℝ)-6/19 = 13/19 by norm_num]

#print axioms anyTarget
#print axioms originalPredicate

/- Change only the optical phase diagnostic. E is the existing temporal
difference from PulsePath. Its samples are staggered by half an interval.
This sensitivity check does not postulate the uniquely physical detector. -/
def electric (P : Block) (i : ℤ) : Sample :=
  { value P i with line := delta (E (step P) i) (E P i) }

theorem eLine {P : Block} {i : ℤ} {T c : ℂ} {p v : ℝ}
    (u : Complex.normSq T = 1) (h : Measured P i T p v) (a : E P i = c*Z T) :
    (electric P i).line = Complex.arg (((v:ℂ)-1+Complex.I*amp)*c) := by
  have nextE : E (step P) i = ((v:ℂ)-1-Complex.I*amp)*Z T := by
    change (step P).2.z i - P.2.z i = _
    rw [← (marks _ _).1,← (marks P i).1,h.tag,h.second,tailZ]
    ring
  change Complex.arg (star (E (step P) i)* E P i) = _
  have b : star (E (step P) i)* E P i =
      (Complex.normSq (Z T):ℂ) * (((v:ℂ)-1+Complex.I*amp)*c) := by
    rw [nextE,a,star_mul,star_sub,star_sub,star_one,star_mul,Complex.star_def,
      Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofReal,
      Complex.normSq_eq_conj_mul_self]
    ring
  rw [b,Complex.arg_ofReal_mul (by rw [Zsize u]; norm_num) _]

theorem atReference {p : ℝ} (hp : p ∈ domain) :
    0 < (electric (run (world p) 4) 64).line ∧
    (electric (run (world p) 4) 64).line < Real.pi/2 := by
  have m := reference hp
  have k : matchAt (run (world p) 4) (launch 64 2 (mark 4) p) 64 := by
    apply atPatch (a:=4) (n:=0) (P:=launch 64 2 (mark 4) p)
    intro j l r
    rw [patches,ite_eq_right (by omega : ¬ j < 16),ite_eq_right (by omega : ¬ j < 48),
      ite_eq_left (by omega : j < 80)]
  have prev : (run (world p) 4).1.z 64 = beforeZ p (mark 4) := by
    simp only [matchAt,pair,get,Prod.mk.injEq,Point.mk.injEq] at k
    rw [k.1.2.2.2]
    simp [launch,layer]
  let c := (1+(amp:ℂ)-deltaW+drag p-Complex.I*amp)
  have a : E (run (world p) 4) 64 = c*Z (mark 4) := by
    rw [E,← (marks _ _).1,m.tag,prev,beforeZ,tailZ]
    unfold c
    push_cast
    ring
  rw [eLine (marked 4) m a]
  let z := ((amp:ℂ)-1+Complex.I*amp)*c
  have d := (bounds hp).2.1
  have pos : 0 < z.re ∧ 0 < z.im := by
    have w := (bounds hp).2.2.1
    simp [z,c,Complex.mul_re,Complex.mul_im,amp,deltaW]
    unfold deltaW at w
    constructor <;> linarith
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr pos.2.le)
    (fun h => pos.2.ne' (Complex.arg_eq_zero_iff.mp h.symm).2),
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl pos.1)⟩

theorem atArrival {P : Block} {i : ℤ} {T : ℂ} {p v : ℝ}
    (u : Complex.normSq T = 1) (h : Measured P i T p v)
    (a : E P i = Z T) (small : v < 1) :
    Real.pi/2 < (electric P i).line := by
  rw [eLine (c:=1) u h (by rw [a,one_mul]),mul_one]
  apply lt_of_not_ge
  rw [Complex.arg_le_pi_div_two_iff]
  have b : 0 < amp := by norm_num [amp,deltaW]
  simp
  exact ⟨small,b.le⟩

theorem opposite {p : ℝ} {P : Block} {i : ℤ} {T : ℂ} {v : ℝ}
    (hp : p ∈ domain) (h : Measured P i T p v)
    (a : Real.pi/2 < (electric P i).line) :
    redshift (electric (run (world p) 4) 64) (electric P i) < 0 := by
  have k := (atReference hp).2.trans a
  have i' : 0 < (electric P i).line := lt_trans (by positivity) a
  have l : (electric P i).clock = clk p := h.clock
  have r : (electric (run (world p) 4) 64).clock = clk p := (reference hp).clock
  have c := (constants hp).2.2
  rw [redshift,frequency,frequency,l,r]
  exact sub_neg.mpr ((div_lt_one (div_pos i' c)).mpr ((div_lt_div_iff_of_pos_right c).mpr k))

theorem electricBlue {p : ℝ} (hp : p ∈ domain) :
    let P := run (world p) 4
    redshift (electric P 64) (electric P 34) < 0 ∧
    redshift (electric P 64) (electric P 4) < 0 := by
  obtain ⟨_,_,_,_,_,v,w⟩ := bounds hp
  have n := nearTrip hp
  have f := farTrip hp
  exact ⟨opposite hp n.finish (atArrival (marked 2) n.finish
    (n.motion 2 (by decide) le_rfl).1 (by linarith)),
    opposite hp f.finish (atArrival (marked 0) f.finish
    (f.motion 4 (by decide) le_rfl).1 (by linarith))⟩

#print axioms electricBlue

/-- Same clock and release, using the original measured records for red,
and the native temporal difference on the same sample indices for blue. -/
theorem oppositeSigns :
    ∃ p ∈ domain, Realization (world p) p ∧ inference (world p) ∧
      (let P := run (world p) 4
       redshift (electric P 64) (electric P 34) < 0 ∧
       redshift (electric P 64) (electric P 4) < 0) := by
  obtain ⟨p,h,w,f⟩ := remoteConclusion
  exact ⟨p,h,w,f,electricBlue h⟩

/-- The path contribution is fixed. The tuning variable enters the
received second-sample coefficients through a common endpoint subtraction. -/
theorem fixedIncrement (p : ℝ) : boost p 4 - boost p 2 = 2*deltaW := by
  unfold boost
  push_cast
  ring

theorem noAcceleration :
    let P := world (1/3)
    let x := deficit (nowAt P 64) (nowAt P 34)
    let y := deficit (nowAt P 64) (nowAt P 4)
    Realization P (1/3) ∧ 0 < x ∧ x < y ∧
    x / age P 34 64 ≤ (y-x) / age P 4 34 := by
  have h : (1/3:ℝ) ∈ domain := by constructor <;> norm_num
  obtain ⟨_,_,_,a,b⟩ := readings h
  obtain ⟨_,_,u,v⟩ := timing h
  dsimp only
  rw [a,b,u,v]
  exact ⟨prepared h,(colors h).1,(colors h).2.1,
    div_le_div_of_nonneg_right rateEnds.1 (by positivity)⟩

#print axioms oppositeSigns
#print axioms fixedIncrement
#print axioms noAcceleration

/-- The material beat used to normalize the optical phase has a large
transient in its magnitude. This is separate from the isolated age clock. -/
def surge (P : Block) (i : ℤ) :=
  460 * ‖beatTag P i‖ < ‖beatTag (step P) i‖

theorem beatGain {p : ℝ} {P : Block} {i : ℤ} {T : ℂ}
    (hp : p ∈ domain) (u : Complex.normSq T = 1) (h : Head P i T p) : surge P i := by
  have a : beatTag P i = (p:ℂ)^2 := by
    rw [(marks P i).2,h.a,h.b,Complex.star_def,Complex.conj_ofReal]
    ring
  have beta : beatTag (step P) i = (A p:ℂ)*((B p:ℂ)+Complex.I)*beatTag P i := by
    rw [(marks _ _).2,(h.clock u).1,(h.clock u).2,a,ac,bc]
    simp only [star_mul,star_neg,Complex.star_def,Complex.conj_ofReal]
    ring
  have bp : 0 < ‖beatTag P i‖ := by
    rw [a]
    exact norm_pos_iff.mpr (pow_ne_zero _ (by exact_mod_cast (bounds hp).1.ne'))
  have g : 21 < B p := by unfold B; nlinarith [sq_nonneg p]
  have f : 22 < A p := by unfold A; linarith
  rw [surge,beta,norm_mul]
  apply mul_lt_mul_of_pos_right _ bp
  apply lt_of_lt_of_le _ (Complex.re_le_norm _)
  simp
  nlinarith

theorem waveGain {p : ℝ} (hp : p ∈ domain) (s : ℤ) (a N : ℕ) (n : 2 ≤ N)
    (h : ∀ j : ℤ, s-↑(a+N)-1 ≤ j → j ≤ s+↑N+↑(a+N)+2 →
      patches p j = seed (launch s N (mark a) p) a) :
    surge (run (world p) (a+N)) (s+N) := by
  let Q := launch s N (mark a) p
  have y : matchAt (run (world p) (a+N)) (run Q N) (s+N) :=
    atPatch (a:=a) (n:=N) (fun j l t => h j (by omega) (by omega))
  have z : matchAt (step (run (world p) (a+N))) (step (run Q N)) (s+N) := by
    rw [←succ,←succ,Nat.add_assoc]
    exact atPatch (a:=a) (n:=N+1) (fun j l t => h j (by omega) (by omega))
  rw [surge,beatSame y,beatSame z]
  exact beatGain hp (marked a) (receive (marked a) (bounds hp).1 n s).1

theorem bothSurge {p : ℝ} (hp : p ∈ domain) :
    surge (run (world p) 4) 4 ∧ surge (run (world p) 4) 34 := by
  constructor
  · apply waveGain hp 0 0 4 (by decide)
    intro j _ u
    rw [patches,ite_eq_left (by omega : j < 16)]
  · apply waveGain hp 32 2 2 (by decide)
    intro j l u
    rw [patches,ite_eq_right (by omega : ¬ j < 16),ite_eq_left (by omega : j < 48)]

#print axioms bothSurge

end
end LeanDarkEnergy.Station.CircularSector.Pulse.RedTeam
