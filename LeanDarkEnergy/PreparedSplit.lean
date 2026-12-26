import LeanDarkEnergy.QuarterCell
import LeanDarkEnergy.RelaxationSplit

/-! A control for identifiability. A prepared transverse checkerboard
can set an instantaneous opposing-cost fraction without changing the
face-only phase flow. It is initial data only. -/
namespace LeanDarkEnergy.PreparedSplit
open LeanDarkEnergy.QuarterCell LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent
noncomputable section

def init (r e : ℝ) (z : ℂ) : State Site where
  chi i := ![(r:ℂ),e*parity i,0]
  psi i := ![0,z*phase i,0]

def count : ℝ := Fintype.card Site

theorem count_pos : 0 < count := by
  unfold count
  exact_mod_cast Fintype.card_pos

theorem densities (r e : ℝ) (z : ℂ) (i : Site) :
    density ((init r e z).chi i) = r^2+e^2 ∧
    density ((init r e z).psi i) = Complex.normSq z ∧
    density (crossAreaField (init r e z) i) = r^2*Complex.normSq z := by
  simp [init,density,crossAreaField,standardCross,Fin.sum_univ_succ,
    map_mul,unit,parity_norm,Complex.normSq_ofReal,pow_two]

theorem orientation (r e : ℝ) (z : ℂ) :
    pattern grid (crossAreaField (init r e z)) := by
  intro i d
  funext j
  fin_cases j <;> simp [crossAreaField,standardCross,init,hopping]
  ring

theorem flow (r e : ℝ) (z : ℂ) (i : Site) (d : C19Neighbor) :
    phaseInflow (c19Weight d) (crossAreaField (init r e z) i)
      (crossAreaField (init r e z) (grid.neighbor i d)) =
      2*c19Weight d/chi0^2*((quarter d).im * (r^2*Complex.normSq z)) := by
  rw [current_split grid _ (orientation r e z),(densities r e z i).2.2]

theorem spring_jump (r e : ℝ) (z : ℂ) (i : Site) (d : C19Neighbor) :
    density (difference ((init r e z).chi i) ((init r e z).chi (grid.neighbor i d))) =
    if d.val < 6 then 4*e^2 else 0 := by
  have h := parity_norm i
  simp only [Complex.normSq_apply] at h
  by_cases hd : d.val < 6
  · simp [density,difference,init,Fin.sum_univ_succ,sign,hd,Complex.normSq_apply,
      Complex.mul_im,Complex.mul_re]
    linear_combination 4*e^2*h
  · simp [density,difference,init,sign,hd]

theorem spring (r e : ℝ) (z : ℂ) (f : Bool) :
    shell f grid (init r e z).chi = count * (if f then 48*e^2 else 0) := by
  have h (i : Site) : (∑ d, weight f d *
      density (difference ((init r e z).chi i) ((init r e z).chi (grid.neighbor i d)))) =
      if f then 48*e^2 else 0 := by
    simp_rw [spring_jump]
    cases f <;> norm_num [weight,Fin.sum_univ_succ,c19Weight]
    ring
  unfold shell count
  simp_rw [h]
  simp

def restore (r e : ℝ) := 3*(r^2+e^2)*(361-(r^2+e^2))^5/19^8
def areaCost (r : ℝ) (z : ℂ) := (24/361)*r^2*Complex.normSq z

theorem ledger (r e : ℝ) (z : ℂ) :
    well (init r e z) = count*restore r e ∧
    load (init r e z) = count*((r^2+e^2)*Complex.normSq z) ∧
    drag true grid (init r e z) = count*(areaCost r z + 48*e^2) ∧
    drag false grid (init r e z) = count*areaCost r z := by
  have h (i : Site) := densities r e z i
  have ha : total (crossAreaField (init r e z)) = count*(r^2*Complex.normSq z) := by
    unfold total count
    simp_rw [fun i => (h i).2.2]
    simp
  refine ⟨?_,?_,?_,?_⟩
  · unfold well radialCoefficient restore count chi0
    simp_rw [fun i => (h i).1]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  · unfold load count
    simp_rw [fun i => (h i).1,fun i => (h i).2.1]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring
  all_goals
    unfold drag areaCost chi0
    rw [spring,twisted _ _ _ (orientation r e z),ha]
    norm_num
    ring

theorem balance (r e : ℝ) (z : ℂ) :
    19*(load (init r e z)+drag false grid (init r e z)) =
    13*resistance grid (init r e z) ↔
    (6*(r^2+e^2)-(168/361)*r^2)*Complex.normSq z = 624*e^2 := by
  obtain ⟨_,hm,hf,he⟩ := ledger r e z
  rw [resistance_test,hm,hf,he]
  unfold areaCost
  constructor
  · intro h
    apply mul_left_cancel₀ count_pos.ne'
    linarith
  · intro h
    linarith [congrArg (fun t => count*t) h]

def intensity (r e : ℝ) := 624*e^2 / (6*(r^2+e^2)-(168/361)*r^2)

private theorem step_of_positive_budget {T : Type} [Fintype T]
    (g : C19Lattice T) (q : State T) (hb : 0 < budget g q) :
    ∀ dt : ℝ, 0 < dt → total q.chi < total (stepChi g q q.chi dt) := by
  intro dt ht
  have hs : 0 < well q - (load q + cost g (crossAreaField q)/chi0^2 + cost g q.chi) := by
    simpa only [budget, sub_sub] using hb
  exact reserve_suffices g q q.chi dt ht le_rfl (sub_pos.mp hs)

section
attribute [local irreducible] init grid load well budget resistance drag total stepChi crossAreaField

theorem prepared (r e : ℝ) (z : ℂ) (hr : 0 < r) (he : 0 < e)
    (hz : Complex.normSq z = intensity r e)
    (enough : (r^2+e^2)*intensity r e+(48/361)*r^2*intensity r e+48*e^2 < restore r e) :
    let q := init r e z
    (load q + drag false grid q)/resistance grid q = 13/19 ∧
    0 < budget grid q ∧
    (∀ dt : ℝ, 0 < dt → total q.chi < total (stepChi grid q q.chi dt)) ∧
    (∀ i : Site, 0 < phaseInflow 2 (crossAreaField q i)
      (crossAreaField q (grid.neighbor i 0))) ∧
    (∀ i (d : C19Neighbor), 6 ≤ d.val → phaseInflow (c19Weight d) (crossAreaField q i)
      (crossAreaField q (grid.neighbor i d)) = 0) := by
  dsimp only
  have hd : 0 < 6*(r^2+e^2)-(168/361)*r^2 := by nlinarith [sq_pos_of_pos hr]
  have hp : 0 < intensity r e := div_pos (by positivity) hd
  obtain ⟨hw,hm,hf,hed⟩ := ledger r e z
  have hb : 0 < budget grid (init r e z) := by
    rw [radial,center,hw,hm,hf,hed]
    unfold areaCost
    rw [hz]
    linarith [mul_lt_mul_of_pos_left enough count_pos]
  have hs := step_of_positive_budget grid (init r e z) hb
  refine ⟨?_,hb,hs,?_,?_⟩
  · have ht := (balance r e z).mpr (by rw [hz,intensity,mul_div_cancel₀ _ hd.ne'])
    have hpos : 0 < resistance grid (init r e z) := by
      unfold resistance
      rw [hm,hf,hed,areaCost,hz]
      have hc := count_pos
      positivity
    apply (div_eq_iff hpos.ne').mpr
    linarith

  · intro i
    have h := flow r e z i 0
    rw [hz] at h
    change 0 < phaseInflow (c19Weight 0) _ _
    rw [h,positive_face_quarter 0 0 (by decide) (by decide), LeanDarkEnergy.GeometryAudit.face_neighbor_weight 0 (by decide)]
    unfold chi0
    positivity
  · intro i d hd'
    rw [flow,edge_quarter_real d hd']
    ring

def sampleR : ℝ := 19*(1-1/128)
def sampleE : ℝ := 1/1000
def sampleZ : ℂ := (Real.sqrt (intensity sampleR sampleE) : ℝ)

theorem witness :
    let q := init sampleR sampleE sampleZ
    (load q + drag false grid q)/resistance grid q = 13/19 ∧
    0 < budget grid q ∧
    (∀ dt : ℝ, 0 < dt → total q.chi < total (stepChi grid q q.chi dt)) ∧
    (∀ i : Site, 0 < phaseInflow 2 (crossAreaField q i)
      (crossAreaField q (grid.neighbor i 0))) ∧
    (∀ i (d : C19Neighbor), 6 ≤ d.val → phaseInflow (c19Weight d) (crossAreaField q i)
      (crossAreaField q (grid.neighbor i d)) = 0) := by
  apply prepared sampleR sampleE sampleZ (by norm_num [sampleR]) (by norm_num [sampleE])
  · rw [sampleZ,Complex.normSq_ofReal,← sq,Real.sq_sqrt]
    norm_num [intensity,sampleR,sampleE]
  · norm_num [intensity,restore,sampleR,sampleE]

end

open LeanDarkEnergy.SlowRelease LeanDarkEnergy.FlatZoom
open LeanDarkEnergy.CapacityBridge LeanDarkEnergy.SpatialRelease

theorem symbol (i : Site) : phaseC19Response grid phase i = 24*phase i := by
  rw [← quarter_symbol]
  unfold phaseC19Response
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [hopping]
  ring

theorem identify (r : ℝ) (z : ℂ) : state phase z r = init r 0 z := by
  have ext : ∀ x y : State Site, x.psi = y.psi → x.chi = y.chi → x = y := by
    rintro ⟨_,_⟩ ⟨_,_⟩; simp; exact fun a b => ⟨a,b⟩
  apply ext
  all_goals
    funext i j
    fin_cases j <;> simp [state,carrierState,init,axisChi,transversePsi]

/-- Exact ratios for the full live carrier, without holding either field.
Multiplied form includes a possible zero of the radius. -/
theorem history (dt d : ℝ) (hd : 0 < d) (u : ℂ) (hi : u.im ≠ 0)
    (a : ℝ) (ha : 0 < a) (n : ℕ) :
    let p := layers phase d (run dt d u a n)
    layers phase d (run dt d u a (n+1)) = (p.2,push grid dt p.1 p.2) ∧
    (∀ f, drag f grid p.2 = (24/361)*load p.2) ∧
    409*(load p.2 + drag false grid p.2) = 385*resistance grid p.2 ∧
    budget grid p.2 = well p.2 - (409/361)*load p.2 := by
  refine ⟨live grid phase unit symbol dt d hd u hi a ha n,?_⟩
  suffices eq : ∀ (r : ℝ) (z : ℂ),
      let q := init r 0 z
      (∀ f, drag f grid q = (24/361)*load q) ∧
      409*(load q + drag false grid q) = 385*resistance grid q ∧
      budget grid q = well q - (409/361)*load q by
    simp only [layers,identify]
    exact eq _ _
  intro r z
  dsimp only
  obtain ⟨_,hm,hf,he⟩ := ledger r 0 z
  rw [radial]
  unfold resistance center
  rw [hm,hf,he]
  unfold areaCost
  refine ⟨?_,by ring,by ring⟩
  intro f
  cases f
  · rw [he,areaCost]; ring
  · rw [hf,areaCost]; ring

theorem parallel_spring (r e : ℝ) (z : ℂ) (i : Site) :
    chiSpringResponse grid (init r e z) i 1 =
    24*((init r e z).chi i 1) := by
  simp only [chiSpringResponse,c19Response,init,sign]
  norm_num [Fin.sum_univ_succ,c19Weight]
  ring

def frequency (r e : ℝ) (z : ℂ) :=
  48+Complex.normSq z+3*(r^2+e^2-361)^5/19^8

theorem parallel_force (r e : ℝ) (z : ℂ) (i : Site) :
    chiAcceleration grid (init r e z) i 1 =
    -(frequency r e z : ℂ)*(init r e z).chi i 1 := by
  obtain ⟨hb,hp,_⟩ := densities r e z i
  simp only [chiAcceleration,parallel_spring,hp,radialCoefficient,hb,frequency,chi0]
  simp [standardCross,c3Conj,init]
  ring

theorem angular_update (r e dt : ℝ) (z v : ℂ) (i : Site)
    (hr : v.re = 1-dt^2*frequency r e z/2)
    (old : Site → C3) (ho : old i 1 = v*(init r e z).chi i 1) :
    stepChi grid (init r e z) old dt i 1 =
      starRingEnd ℂ v*(init r e z).chi i 1 := by
  have k : starRingEnd ℂ v = 2-(dt:ℂ)^2*frequency r e z-v := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,pow_two]
    nlinarith
  rw [stepChi,LeanDarkEnergy.PopulationBound.stepVector,parallel_force,ho,k]
  ring

theorem angular_start (r e dt : ℝ) (z v : ℂ) (i : Site)
    (hu : Complex.normSq v = 1)
    (hr : v.re = 1-dt^2*frequency r e z/2)
    (old : Site → C3) (ho : old i 1 = v*(init r e z).chi i 1) :
    Complex.normSq (stepChi grid (init r e z) old dt i 1) = e^2 ∧
    Complex.normSq (stepChi grid (init r e z) old dt i 1 - (init r e z).chi i 1) +
    Complex.normSq (old i 1 - (init r e z).chi i 1) =
      2*dt^2*frequency r e z*e^2 := by
  have hb : Complex.normSq ((init r e z).chi i 1) = e^2 := by
    simp [init,map_mul,parity_norm,Complex.normSq_ofReal,pow_two]
  rw [angular_update r e dt z v i hr old ho,ho]
  have hn (w : ℂ) (hw : Complex.normSq w = 1) (hrw : w.re = v.re) :
      Complex.normSq (w*(init r e z).chi i 1 - (init r e z).chi i 1) =
      dt^2*frequency r e z*e^2 := by
    rw [← sub_one_mul,map_mul,hb]
    have hc : Complex.normSq (w-1) = dt^2*frequency r e z := by
      simp [Complex.normSq_apply] at hw ⊢
      nlinarith
    rw [hc]
  rw [hn v hu rfl, hn (starRingEnd ℂ v) (by rw [Complex.normSq_conj,hu]) (by simp)]
  rw [map_mul,Complex.normSq_conj,hu,hb]
  exact ⟨one_mul _,by ring⟩

/-- The extra time-link contribution of the rotating component
cancels its radial force cost at launch, including its direct spring. -/
theorem cancellation (r e : ℝ) (z : ℂ) :
    budget grid (init r e z) + count * frequency r e z * e^2 =
      count * r^2 * (3*(361-(r^2+e^2))^5/19^8 - (409/361)*Complex.normSq z) := by
  obtain ⟨hw,hm,hf,he⟩ := ledger r e z
  rw [radial,center,hw,hm,hf,he]
  unfold restore areaCost frequency
  ring

end
end LeanDarkEnergy.PreparedSplit
