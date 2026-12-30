import LeanDarkEnergy.RisingCarrier

/-! Exact local compatibility for a live, occupied C19 link.
The two adjacent clock intervals exist on the same fields. They have
not been identified with the lookback intervals of distant emissions. -/
namespace LeanDarkEnergy.Station.CircularSector.Rising
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 1800000

def earlier := Real.arctan dt
def recent := Real.arctan (dt/(1-dt^2*125))
def startColor := Real.arctan (s/c) / earlier

/-- The incoming phase and material beat are the same at every site.
No numerical evolution or assigned target redshift. -/
theorem commonSource (f : Profile) (i : ℤ) :
    delta (beat ((fields f.o).psi i)) (beat ((fields f.q).psi i)) = earlier ∧
    delta (helix ((fields f.q).chi i)) (helix ((fields f.o).chi i)) =
      Real.arctan (s/c) ∧ (f.obs i).clock = recent := by
  have b := f.prepared i
  have bp : 0 < Complex.normSq (f.q.b i * star (f.q.a i)) :=
    Complex.normSq_pos.mpr b.beat
  have k : star (f.o.b i * star (f.o.a i)) * (f.q.b i * star (f.q.a i)) =
      (Complex.normSq (f.q.b i * star (f.q.a i)) : ℂ) * (1+Complex.I*dt) := by
    rw [b.oldA,b.oldB,mul_assoc,star_mul,star_sub,star_mul Complex.I,star_one,Complex.star_def,
      Complex.conj_I,Complex.conj_ofReal,Complex.normSq_eq_conj_mul_self]
    ring
  have w : star (f.q.z i) * f.o.z i =
      (Complex.normSq (f.q.z i) : ℂ) * ((c:ℂ)+Complex.I*s) := by
    rw [b.oldZ,Complex.normSq_eq_conj_mul_self,Complex.star_def]
    ring
  refine ⟨?_,?_,(f.detector i).2.1⟩
  · simp only [fields,(readout _ _).2,delta]
    rw [k,Complex.arg_ofReal_mul bp _,phaseSlope _ (by simp)]
    simp [earlier]
  · simp only [fields,(readout _ _).1,delta]
    rw [w,Complex.arg_ofReal_mul (Complex.normSq_pos.mpr b.light) _,
      phaseSlope _ (by norm_num [c,dt])]
    simp

def width (r : ℝ) :=
  2-c-dt^2*(125-361+361*shape ((361-(r^2+2))/361)+2*12)
def tone (r : ℝ) := Real.arctan (s/width r) / recent
def dropAt (r : ℝ) := 1-tone r/tone 11

theorem widthAt (f : Profile) (i : ℤ) : f.A i = width (f.r i) := by
  rw [Profile.A,inPhase,loadIdentity,f.mass,lack,f.size,Profile.rho,width]

theorem toneAt (f : Profile) (i : ℤ) : frequency (f.obs i) = tone (f.r i) := by
  rw [Profile.obs,phaseLaw (f.prepared i) (by norm_num [dt])]
  change Real.arctan (s / f.A i) / recent = _
  rw [widthAt]
  rfl

/-- Infinitely many sites, with a near region at the variable middle
radius. Only the initial layers are prepared. -/
def profile (u : ℝ) (hu : u ∈ Icc (10:ℝ) 11) : Profile where
  r j := if j ≤ 0 then 11 else if j = 1 then u else 10
  low := by intro j; split_ifs <;> first | exact hu.1 | norm_num
  high := by intro j; split_ifs <;> first | exact hu.2 | norm_num

theorem colorsAt (u : ℝ) (hu : u ∈ Icc (10:ℝ) 11) :
    let f := profile u hu
    deficit (f.obs 0) (f.obs 1) = dropAt u ∧ deficit (f.obs 0) (f.obs 2) = dropAt 10 := by
  dsimp only [deficit]
  simp only [toneAt]
  simp [profile,dropAt]

theorem spanOfColors :
    0 < dropAt 10 ∧ dropAt 10 ≤ 0.1 ∧ dropAt 11 = 0 ∧
    ContinuousOn dropAt (Icc (10:ℝ) 11) := by
  let f := profile (21/2) (by constructor <;> norm_num)
  have a : f.r 2 < f.r 1 := by norm_num [f,profile]
  have b : f.r 1 < f.r 0 := by norm_num [f,profile]
  have q := (colorsAt (21/2) (by constructor <;> norm_num)).2
  have r : f.r 0 = 11 := rfl
  have p := (f.detector 0).1
  have pos : 0 < frequency (f.obs 0) := div_pos p.2.1 p.1
  have nz : 0 < tone 11 := by rw [← r,← toneAt]; exact pos
  refine ⟨?_,?_,by rw [dropAt,div_self nz.ne',sub_self],?_⟩
  · rw [← q]
    exact sub_pos.mpr ((div_lt_one pos).mpr (f.localOrder (a.trans b)))
  · rw [← q]
    exact (f.ordered a b).2.2
  have w : Continuous width := by unfold width shape; fun_prop
  have ok : ∀ u ∈ Icc (10:ℝ) 11, width u ≠ 0 := by
    intro u hu
    have p1 := ((profile u hu).prepared 1).realPart
    change 0 < (profile u hu).A 1 at p1
    rw [widthAt] at p1
    simpa [profile] using p1.ne'
  exact continuousOn_const.sub ((Real.continuous_arctan.comp_continuousOn
    (continuousOn_const.div w.continuousOn ok)).div_const recent |>.div_const (tone 11))

/-- Independent of the fraction m. The clock and optical intervals
are supplied by the same two-layer preparation and the native push. -/
def localFit (f : Profile) (m : ℝ) : Prop :=
  let x := deficit (f.obs 0) (f.obs 1)
  let y := deficit (f.obs 0) (f.obs 2)
  let d := (f.obs 0).clock
  let e := delta (beat ((fields f.o).psi 0)) (beat ((fields f.q).psi 0))
  0 < redshift (f.obs 0) (f.obs 1) ∧ redshift (f.obs 0) (f.obs 1) <
    redshift (f.obs 0) (f.obs 2) ∧ y ≤ 0.1 ∧
    (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
    ∃ H, fitsBoth x y d e m H ∧
      ∀ n G, n ∈ Icc (0:ℝ) 1 → fitsBoth x y d e n G → n = m

attribute [local irreducible] weight den span gap fitsBoth Profile.obs Profile.q Profile.o dropAt earlier recent

/-- Any allowed comparison fraction can be reached by varying the
intermediate preparation. Thus fitting one is not a selection law. -/
theorem compatible {m : ℝ} (hm : m ∈ Icc (0:ℝ) (1/3)) :
    ∃ f : Profile, localFit f m := by
  obtain ⟨p,y,z,cont⟩ := spanOfColors
  have ep : 0 < earlier := by unfold earlier; exact Real.arctan_pos.mpr (by norm_num [dt])
  have dp : 0 < recent := by unfold recent; exact Real.arctan_pos.mpr (by norm_num [dt])
  have w := positive (m:=m) ⟨hm.1,by linarith [hm.2]⟩ le_rfl p y
  let g (u : ℝ) := -gap (dropAt u) (dropAt 10) recent earlier m
  have cg : ContinuousOn g (Icc 10 11) := by
    have a : ContinuousOn (fun u => span m 0 (dropAt u)) (Icc 10 11) :=
      (spanEndpoints m).comp_continuousOn (continuousOn_const.prodMk cont)
    have b : ContinuousOn (fun u => span m (dropAt u) (dropAt 10)) (Icc 10 11) :=
      (spanEndpoints m).comp_continuousOn (cont.prodMk continuousOn_const)
    unfold g gap
    exact ((continuousOn_const.mul a).sub (continuousOn_const.mul b)).neg
  have left : g 10 < 0 := by
    simp only [g,gap,show span m (dropAt 10) (dropAt 10) = 0 by simp [span],mul_zero,sub_zero]
    exact neg_neg_of_pos (mul_pos ep w)
  have right : 0 < g 11 := by
    simp only [g,gap,z,show span m 0 0 = 0 by simp [span],mul_zero,zero_sub,neg_neg]
    exact mul_pos dp w
  obtain ⟨u,hu,zero⟩ := intermediate_value_Icc (by norm_num : (10:ℝ) ≤ 11) cg
    (show (0:ℝ) ∈ Icc (g 10) (g 11) from ⟨left.le,right.le⟩)
  have lo := lt_of_le_of_ne hu.1 (fun e => left.ne (e.symm ▸ zero))
  have hi := lt_of_le_of_ne hu.2 (fun e => right.ne' (e ▸ zero))
  let f := profile u hu
  have a : f.r 2 < f.r 1 := by simpa [f,profile] using lo
  have b : f.r 1 < f.r 0 := by simpa [f,profile] using hi
  have v := (f.detector 0).1
  have fr : 0 < frequency (f.obs 0) := div_pos v.2.1 v.1
  have x : 0 < deficit (f.obs 0) (f.obs 1) :=
    sub_pos.mpr ((div_lt_one fr).mpr (f.localOrder b))
  have xy : deficit (f.obs 0) (f.obs 1) < deficit (f.obs 0) (f.obs 2) :=
    sub_lt_sub_left ((div_lt_div_iff_of_pos_right fr).mpr (f.localOrder a)) _
  obtain ⟨one,two,band⟩ := f.ordered a b
  obtain ⟨clock,_,date⟩ := commonSource f 0
  refine ⟨f,one,two,band,?_⟩
  rw [clock,date]
  apply (oneCondition hm x xy band dp ep).mp
  rw [(colorsAt u hu).1,(colorsAt u hu).2]
  exact neg_eq_zero.mp zero

theorem localSix : ∃ f : Profile, localFit f (6/19) :=
  compatible (by constructor <;> norm_num)

end
end LeanDarkEnergy.Station.CircularSector.Rising
