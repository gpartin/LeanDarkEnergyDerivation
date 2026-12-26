import LeanDarkEnergy.LiveResponse

namespace LeanDarkEnergy.FaceFamily
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.ScaledCarrier LeanDarkEnergy.FlatZoom
open LeanDarkEnergy.QuarterCell LeanDarkEnergy.PreparedSplit
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.LiveResponse
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.CollectiveResponse
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.TransportSplit LeanDarkEnergy.SpatialRelease
open Filter Topology
noncomputable section

def faces (q : State Site) : Prop :=
  (∀ i : Site, ∀ axis : Fin 3, ∀ d : C19Neighbor, d.val < 6 → c19Coord axis d = 1 →
    0 < phaseInflow (c19Weight d) (crossAreaField q i)
      (crossAreaField q (grid.neighbor i d))) ∧
  (∀ i : Site, ∀ d : C19Neighbor, 6 ≤ d.val →
    phaseInflow (c19Weight d) (crossAreaField q i)
      (crossAreaField q (grid.neighbor i d)) = 0)

theorem transport (t : ℝ) (q : Orbit) (ht : 0 < t) (hr : 0 < r t q)
    (hp : 0 < Complex.normSq q.z) : faces (packet t q).2 := by
  have hx : (packet t q).2 = init (r t q) 0 (lift t q).z :=
    identify _ _
  rw [hx]
  constructor
  · intro i axis d hd ha
    rw [flow,positive_face_quarter axis d hd ha,norm_lift,
        LeanDarkEnergy.GeometryAudit.face_neighbor_weight d hd]
    unfold chi0
    positivity
  · intro i d hd
    rw [flow,edge_quarter_real d hd]
    ring

theorem continuous_speed (dt : ℝ) (u : ℂ) (a : ℝ) (n : ℕ) :
    Continuous (fun t => speed dt u a t n) := by
  induction n with
  | zero => simp only [speed]; exact continuous_const
  | succ n ih =>
    obtain ⟨hz,_,hy,_⟩ := ScaledCarrier.regular dt u a n
    have hp := Complex.continuous_normSq.comp hz
    simp only [Function.comp_def] at hp
    simp only [speed,A,r,radial,radius,bare]
    fun_prop

def normalized (t : ℝ) (q : Orbit) := radial t q / bare t q.y
def measured (dt t s : ℝ) (q : Orbit) :=
  curve t dt s q / ((r t q)^2 * bare t q.y)

def stepData (dt : ℝ) (p w : State Site × State Site) :=
  (inc w-inc p)/(2*dt^2*well p.2)

theorem ratios (dt : ℝ) (u : ℂ) (a t : ℝ) (n : ℕ) (ht : 0 < t)
    (hd : 0 < dt) (hr : 0 < r t (orbit dt u a t n))
    (hb : 0 < bare t (orbit dt u a t n).y) :
    let q := orbit dt u a t n
    let x := path dt u a t
    0 < well (x n).2 ∧ fraction grid (x n).2 = normalized t q ∧
    stepData dt (x n) (x (n+1)) = measured dt t (speed dt u a t n) q := by
  have hc := count_pos
  dsimp only
  rw [stepData,curvature]
  unfold path fraction normalized measured
  rw [(fields _ _).1,(fields _ _).2]
  exact ⟨by positivity,by field_simp,by field_simp⟩

theorem nearby (dt : ℝ) (u : ℂ) (a : ℝ) (n : ℕ)
    (hd : 0 < dt) (hu : Circular dt u) (ha : 0 < a)
    (l h : ℝ) (hl : l < 1-(409/361)*a^2/(3*19^2))
    (hh : 1-(409/361)*a^2/(3*19^2) < h) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      let x := path dt u a t
      faces (x n).2 ∧ 0 < well (x n).2 ∧
      fraction grid (x n).2 ∈ Set.Ioo l h ∧
      stepData dt (x n) (x (n+1)) ∈ Set.Ioo l h := by
  let q := fun t => orbit dt u a t n
  obtain ⟨hz,_,hy,_⟩ := ScaledCarrier.regular dt u a n
  have hp : Continuous (fun t => Complex.normSq (q t).z) :=
    Complex.continuous_normSq.comp hz
  change Continuous (fun t => (q t).y) at hy
  obtain ⟨p0,_,y0,_⟩ := ScaledCarrier.zero dt u a hu n
  change Complex.normSq (q 0).z = a^2 at p0
  change (q 0).y = 1 at y0
  have rc : Continuous (fun t => r t (q t)) := by unfold r radius; fun_prop
  have bc : Continuous (fun t => bare t (q t).y) := by unfold bare; fun_prop
  have fc : Continuous (fun t => radial t (q t)) := by unfold radial; fun_prop
  have sc := continuous_speed dt u a n
  have r0 : 0 < r 0 (q 0) := by norm_num [r,radius]
  have b0 : 0 < bare 0 (q 0).y := by norm_num [bare,y0]
  have nc : ContinuousAt (fun t => normalized t (q t)) 0 :=
    fc.continuousAt.div bc.continuousAt b0.ne'
  have ac : Continuous (fun t => A t (q t)) := rc.mul fc
  have prefactor : Continuous (fun t : ℝ => dt^2*t^10/2) :=
    ((continuous_const : Continuous (fun _ : ℝ => dt^2)).mul (continuous_id.pow 10)).div_const 2
  have cc : Continuous (fun t => curve t dt (speed dt u a t n) (q t)) := by
    unfold curve
    exact ((rc.pow 2).mul fc).add (prefactor.mul (((sc.add ac).pow 2).add (sc.pow 2)))
  have dc : Continuous (fun t => (r t (q t))^2 * bare t (q t).y) := (rc.pow 2).mul bc
  have mc : ContinuousAt (fun t => measured dt t (speed dt u a t n) (q t)) 0 :=
    cc.continuousAt.div dc.continuousAt (mul_pos (pow_pos r0 2) b0).ne'
  have hu0 : normalized 0 (q 0) ∈ Set.Ioo l h := by
    rw [show normalized 0 (q 0) = 1-(409/361)*a^2/(3*19^2) by
      simp [normalized,radial,bare,p0,y0]; ring]
    exact ⟨hl,hh⟩
  have hv0 : measured dt 0 (speed dt u a 0 n) (q 0) ∈ Set.Ioo l h := by
    rw [show measured dt 0 (speed dt u a 0 n) (q 0) = normalized 0 (q 0) by
      simp only [measured,curve,normalized,zero_pow (by decide : 10 ≠ 0),mul_zero,zero_div,zero_mul,add_zero]
      field_simp]
    exact hu0
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, 0 < Complex.normSq (q t).z ∧ 0 < r t (q t) ∧
      0 < bare t (q t).y ∧ normalized t (q t) ∈ Set.Ioo l h ∧
      measured dt t (speed dt u a t n) (q t) ∈ Set.Ioo l h :=
    (hp.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [p0]; positivity))).and
      ((rc.continuousAt.eventually (lt_mem_nhds r0)).and
      ((bc.continuousAt.eventually (lt_mem_nhds b0)).and
      ((nc.eventually (isOpen_Ioo.mem_nhds hu0)).and (mc.eventually (isOpen_Ioo.mem_nhds hv0)))))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos,h0.filter_mono nhdsWithin_le_nhds] with t ht hgood
  obtain ⟨p,rr,b,l1,l2⟩ := hgood
  obtain ⟨w,f,m⟩ := ratios dt u a t n ht hd rr b
  exact ⟨transport t _ ht rr p,w,by rw [f]; exact l1,by rw [m]; exact l2⟩

end
end LeanDarkEnergy.FaceFamily
