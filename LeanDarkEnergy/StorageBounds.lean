import LeanDarkEnergy.StoredLedger
import LeanDarkEnergy.CurrentFloor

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

theorem well_cap (d y : ℝ) (hd : 0 < d) (hu : d ≤ 1/128)
    (hl : 7/8 ≤ y) (hy : y ≤ 1) :
    0 ≤ radialWell ((radius d y)^2) ∧ radialWell ((radius d y)^2) ≤ 255*d^5 ∧
    (radius d y)^2 ≤ 361 := by
  have r : 0 ≤ 361-(radius d y)^2 := by
    unfold radius
    have : 0 ≤ d*y := mul_nonneg hd.le (by linarith)
    have u := mul_le_of_le_one_right hd.le hy
    nlinarith
  have b : 361-(radius d y)^2 ≤ 361*d := by
    unfold radius
    linarith only [sq_nonneg (d*y),mul_le_of_le_one_right hd.le hy]
  refine ⟨by unfold radialWell; positivity,?_,by linarith⟩
  unfold radialWell chi0
  linarith only [pow_le_pow_left₀ r b 6,mul_le_mul_of_nonneg_left hu (pow_pos hd 5).le,
    pow_pos hd 5]

theorem projected (h : Horizon d N) (n : ℕ) (_hn : n ≤ N) :
    let p := trace d n
    let r := radius d (track d n).y
    let a := normSq (track d n).z
    motion p = count*(normSq (waveSpeed d n)/2) ∧
    restH p = count*((radialSpeed d n)^2/2 + radialWell (r^2)) ∧
    selfU p.2 = count*(a^2/4) ∧
    shared grid p.2 = count*(409/722*r^2*a) ∧
    faceH p = count*(12/361*r^2*a) := by
  let r := radius d (track d n).y
  let z := (track d n).z
  have nxt : nextPair (trace d n) = trace d (n+1) := (native_step h n).symm
  have psi (i : Site) : density ((vel (trace d n)).psiDot i) = normSq (waveSpeed d n) := by
    rw [vel,nxt]
    have k : (velocity (trace d n).1 (trace d (n+1)).2).psiDot i =
        transversePsi 1 (waveSpeed d n * phase i) := by
      funext j
      fin_cases j <;> simp [velocity,c3Scale,difference,trace,layers,state,carrierState,
        transversePsi,waveSpeed]
      ring
    rw [k]
    norm_num [density,transversePsi,Fin.sum_univ_succ,map_mul,unit]
  have chi (i : Site) : density ((vel (trace d n)).chiDot i) = (radialSpeed d n)^2 := by
    rw [vel,nxt]
    have k : (velocity (trace d n).1 (trace d (n+1)).2).chiDot i = axisChi (radialSpeed d n) := by
      funext j
      fin_cases j <;> simp [velocity,c3Scale,difference,trace,layers,state,carrierState,
        axisChi,radialSpeed]
    rw [k,density_axisChi]
  have p (i : Site) : density ((trace d n).2.psi i) = normSq z := by
    norm_num [trace,layers,state,carrierState,density,transversePsi,Fin.sum_univ_succ,map_mul,unit,z]
  have c (i : Site) : (trace d n).2.chi i = axisChi r := rfl
  have zero : cost grid (trace d n).2.chi = 0 := by simp [cost,c,difference,density]
  have a : shared grid (trace d n).2 = (NonuniformBudget.load (trace d n).2 +
      drag true grid (trace d n).2 + drag false grid (trace d n).2)/2 := by
    unfold shared drag
    rw [← split] at zero
    rw [← split]
    unfold chi0
    linarith only [zero]
  have K := current_cost r z
  change NonuniformBudget.load (trace d n).2 = _ ∧ drag true grid (trace d n).2 = _ ∧
    drag false grid (trace d n).2 = _ ∧ _ at K
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [motion,total,psi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count]; ring
  · rw [restH,chiOnly,zero]
    simp only [total,wellU,chi,c,density_axisChi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,r]
    ring
  · simp only [selfU,p,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,z]
  · rw [a,K.1,K.2.1,K.2.2.1]; unfold faceRate r z; ring
  · rw [faceH,K.2.1]; unfold faceRate r z; ring

def strictBudget (p : Pair) :=
  0 < totalH p ∧ 9*totalH p < 28*motion p ∧
  40*restH p < totalH p ∧ 10*faceH p < totalH p

theorem central_bounds (h : LongRun d N) (n : ℕ) (hn : n < N) :
    strictBudget (trace d n) := by
  obtain ⟨a,b,c,f,g⟩ := projected h.toHorizon n hn.le
  obtain ⟨l,u⟩ := range_y h.toHorizon n hn.le
  obtain ⟨w,y,r⟩ := well_cap _ _ h.small h.tiny l u
  have p := sharpIntensity h n hn.le
  have pp := Complex.normSq_nonneg (track d n).z
  have t := pow_pos h.small 5
  have v := kinetic_floor h n hn.le
  have j := radial_cap h n hn
  have z : normSq (track d n).z ≤ 1 := by linarith [pow_le_pow_left₀ h.small.le h.tiny 5]
  have m := mul_le_mul_of_nonneg_right r pp
  have e := mul_nonneg (sq_nonneg (radius d (track d n).y)) pp
  have o := mul_le_mul_of_nonneg_right z pp
  have k := count_pos
  unfold strictBudget
  rw [decomposition,a,b,c,f,g]
  have fact (x : ℝ) (u : 0 < x) := mul_pos k u
  and_intros <;> apply sub_pos.mp <;> simp only [← mul_assoc] <;>
    ring_nf <;> linarith only [mul_lt_mul_of_pos_left v k, mul_lt_mul_of_pos_left p k,
    mul_le_mul_of_nonneg_left y k.le,mul_le_mul_of_nonneg_left j k.le,
    mul_le_mul_of_nonneg_left m k.le,mul_le_mul_of_nonneg_left o k.le,
    fact _ t,mul_nonneg k.le w,mul_nonneg k.le e,
    mul_nonneg k.le (sq_nonneg (normSq (track d n).z)),
    mul_nonneg k.le (sq_nonneg (radialSpeed d n)),mul_nonneg k.le pp]

end
end LeanDarkEnergy.Stored
