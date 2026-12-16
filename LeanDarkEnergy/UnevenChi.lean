import LeanDarkEnergy.DensityPair

/-! Unequal amplitudes, beyond unequal complex vectors. -/
namespace LeanDarkEnergy.EdgeEvolution
open LeanDarkEnergy.FiniteHistory LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.RelaxationWindow (History)
open Filter Topology
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.RelaxationSplit
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.IntervalCapacity
open LeanDarkEnergy.PreparedSplit LeanDarkEnergy.CapacityBridge
open LeanDarkEnergy.CarrierCapacity LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.FlatZoom LeanDarkEnergy.FaceNeighborhood
open LeanDarkEnergy.FaceFamily LeanDarkEnergy.TransportSplit
open LeanDarkEnergy.PsiPhaseCurrent LeanDarkEnergy.BlochCarrierReduction
open Complex (normSq)
noncomputable section

open LeanDarkEnergy.PopulationBound

theorem remote : profilePair testSite = 0 := by
  have p : testSite ≠ plus := by
    intro h
    exact (by decide : (1:ZMod 4) ≠ 0) (congrFun h 1)
  have m : testSite ≠ minus := by
    intro h
    exact (by decide : (1:ZMod 4) ≠ 0) (congrFun h 1)
  simp [profilePair,p,m]

theorem edges_untouched (d : C19Neighbor) (hd : 6 ≤ d.val) :
    profilePair (grid.neighbor zeroSite d) = 0 ∧ profilePair (grid.neighbor testSite d) = 0 := by
  have k (t : Site) (h : t 0 = 0 ∨ t 1 ≠ 0 ∨ t 2 ≠ 0) : profilePair t = 0 := by
    have p : t ≠ plus := by
      intro e
      subst t
      exact (by decide : ¬ (plus 0 = 0 ∨ plus 1 ≠ 0 ∨ plus 2 ≠ 0)) h
    have m : t ≠ minus := by
      intro e
      subst t
      exact (by decide : ¬ (minus 0 = 0 ∨ minus 1 ≠ 0 ∨ minus 2 ≠ 0)) h
    simp [profilePair,p,m]
  have h : ∀ b : C19Neighbor, 6 ≤ b.val →
      ((grid.neighbor zeroSite b) 0 = 0 ∨ (grid.neighbor zeroSite b) 1 ≠ 0 ∨
         (grid.neighbor zeroSite b) 2 ≠ 0) ∧
      ((grid.neighbor testSite b) 0 = 0 ∨ (grid.neighbor testSite b) 1 ≠ 0 ∨
         (grid.neighbor testSite b) 2 ≠ 0) := by decide
  exact ⟨k _ (h d hd).1,k _ (h d hd).2⟩

theorem matching (r : ℝ) (z : ℂ) (e : ℝ) :
    let q := shapedState r z (shape e)
    let w := crossAreaField q
    realPair (w zeroSite) (areaResponse grid q zeroSite) =
      realPair (w testSite) (areaResponse grid q testSite) := by
  let q := shapedState r z (shape e)
  let w := crossAreaField q
  have t (i : Site) : realPair (w i) (w i) = r^2*normSq z*shape e i*shape e i := by
    have k : w i = ![0,0,(r:ℂ)*(z*(shape e i*phase i))] := by
      funext j
      fin_cases j <;> simp [w,q,crossAreaField,shapedState,state,carrierState,
        standardCross,axisChi,transversePsi,envelope]
    have self (v : C3) : realPair v v = density v := by
      unfold realPair density
      apply Finset.sum_congr rfl
      intro j _
      simp [Complex.mul_re,Complex.normSq_apply]
    rw [self,k]
    simp [density,Fin.sum_univ_succ,map_mul,unit,Complex.normSq_ofReal]
    ring
  have g (i : Site) (d : C19Neighbor) :
      grad (w i) (w (grid.neighbor i d)) =
      r^2*normSq z*shape e i*shape e i -
      r^2*normSq z*shape e i*shape e (grid.neighbor i d)*(quarter d).re := by
    rw [← t i,← (quadratures r z (shape e) i d).1]
    change grad (w i) (w (grid.neighbor i d)) = realPair (w i) (w i) -
      realPair (w i) (w (grid.neighbor i d))
    unfold grad realPair
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [difference,mul_sub]
  change realPair (w zeroSite) (c19Response grid w zeroSite) =
    realPair (w testSite) (c19Response grid w testSite)
  rw [gather,gather]
  apply Finset.sum_congr rfl
  intro d _
  rw [g,g]
  by_cases hd : d.val < 6
  · have k : (quarter d).re = 0 := by fin_cases d <;> norm_num [quarter,turn,c19Coord] at *
    simp [k,shape,base_value,remote]
  · obtain ⟨a,b⟩ := edges_untouched d (by omega)
    simp [shape,base_value,remote,a,b]

theorem projected (r : ℝ) (z : ℂ) (a : Site → ℝ) (i : Site) :
    let q := shapedState r z a
    let c := axisChi r
    realPair c (chiAcceleration grid q i) =
      -(normSq z*(a i)^2+radialCoefficient q i)*density c -
      2/chi0^2*realPair (crossAreaField q i) (areaResponse grid q i) := by
  let q := shapedState r z a
  have w : chiSpringResponse grid q i = fun _ => 0 := by
    funext j
    simp [q,chiSpringResponse,c19Response,shapedState,state,carrierState]
  have p : density (q.psi i) = normSq z*(a i)^2 := by
    simp [q,shapedState,state,carrierState,density,transversePsi,envelope,
      Fin.sum_univ_succ,map_mul,unit,Complex.normSq_ofReal,pow_two]
  have k := on_site (q.chi i) (q.psi i) (areaResponse grid q i) (chiSpringResponse grid q i)
    (density (q.psi i)+radialCoefficient q i) (2/chi0^2)
  change realPair (q.chi i) (chiAcceleration grid q i) = _ at k
  rw [w,p,show realPair (q.chi i) (fun _ => 0) = 0 by simp [realPair],mul_zero,sub_zero] at k
  exact k

theorem amplitude_identity (r : ℝ) (v : C3) (h1 : v 1 = 0) (h2 : v 2 = 0) :
    r^2*density v = (realPair (axisChi r) v)^2+(imagPair (axisChi r) v)^2 := by
  simp [density,realPair,imagPair,axisChi,h1,h2,Fin.sum_univ_succ,Complex.normSq_apply]
  ring

theorem axial (r : ℝ) (z : ℂ) (a : Site → ℝ) (i : Site) :
    let q := shapedState r z a
    chiAcceleration grid q i 1 = 0 ∧ chiAcceleration grid q i 2 = 0 := by
  have k (j : Site) : crossAreaField (shapedState r z a) j 0 = 0 := by
    simp [crossAreaField,shapedState,state,carrierState,axisChi,standardCross]
  have t : areaResponse grid (shapedState r z a) i 0 = 0 := by
    simp [areaResponse,c19Response,k]
  let q := shapedState r z a
  have w : chiSpringResponse grid q i = fun _ => 0 := by
    funext j
    simp [q,chiSpringResponse,c19Response,shapedState,state,carrierState]
  have u : q.psi i 0 = 0 := rfl
  have h : q.chi i 1 = 0 := rfl
  have m : q.chi i 2 = 0 := rfl
  change areaResponse grid q i 0 = 0 at t
  change chiAcceleration grid q i 1 = 0 ∧ chiAcceleration grid q i 2 = 0
  simp [chiAcceleration,standardCross,c3Conj,t,w,u,h,m]

theorem radius_split (x : History) (dt r : ℝ) (z : ℂ) (e : ℝ)
    (live : Clump.Free grid dt x) (ht : 0 < dt)
    (old : ∀ i, (x 0).1.chi i = axisChi r)
    (now : (x 0).2 = shapedState r z (shape e))
    (hr : 0 < r) (hz : 0 < normSq z) (he : 0 < e) (hm : e < 1) :
    density ((x 1).2.chi testSite) < density ((x 1).2.chi zeroSite) := by
  let c := axisChi r
  let v := (x 1).2.chi
  let f := chiAcceleration grid (shapedState r z (shape e))
  have nv (i) : (x 0).2.chi i = axisChi r := by rw [now]; rfl
  have mv (i) : v i = stepVector c c (f i) dt := by
    unfold v
    rw [live 0]
    change stepVector _ _ _ _ = _
    rw [old,nv,now]
  have ax (i) := axial r z (shape e) i
  have norm (i) : r^2*density (v i) =
      (realPair c (v i))^2+(imagPair c (v i))^2 := by
    apply amplitude_identity
    · rw [mv]
      simp [stepVector,c,axisChi,f,(ax i).1]
    · rw [mv]
      simp [stepVector,c,axisChi,f,(ax i).2]
  have h : realPair c (f zeroSite) = realPair c (f testSite) := by
    unfold f c
    rw [projected,projected,matching]
    have b : shape e zeroSite = shape e testSite := by simp [shape,base_value,remote]
    rw [b]
    rfl
  have proj (i) : realPair c (v i) = realPair c c + dt^2*realPair c (f i) := by
    rw [mv]
    unfold realPair
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [stepVector,Complex.mul_re,Complex.mul_im,pow_two]
    ring
  obtain ⟨a,b⟩ := different r z e hr hz he hm
  have ip : 0 < imagPair c (v zeroSite) := by
    rw [show imagPair c (v zeroSite) = _ from charged_jump x dt live c old nv zeroSite,now]
    exact mul_pos (sq_pos_of_pos ht) a
  have iz : imagPair c (v testSite) = 0 := by
    rw [show imagPair c (v testSite) = _ from charged_jump x dt live c old nv testSite,now,b,mul_zero]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg r)
  change r^2*density (v testSite) < r^2*density (v zeroSite)
  rw [norm,norm,iz,proj,proj,h]
  linarith only [sq_pos_of_pos ip]

end
end LeanDarkEnergy.EdgeEvolution
