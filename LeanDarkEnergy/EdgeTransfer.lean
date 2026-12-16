import LeanDarkEnergy.EdgeEvolution

/-! Exact reciprocal phase link and its first direct spring response. -/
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

def influx (q : State Site) (i : Site) := ∑ d, flux q i d

theorem reciprocal (p c G H : C3) (a b f : ℝ) :
    imagPair c (fun j => -(a:ℂ)*c j - (b:ℂ)*standardCross (c3Conj p) G j - 2*H j) =
    imagPair p (fun j => -(f:ℂ)*p j - (b:ℂ)*standardCross G (c3Conj c) j) -
      2*imagPair c H := by
  simp [imagPair,Fin.sum_univ_succ,standardCross,c3Conj,Complex.mul_re,Complex.mul_im]
  ring

theorem link_change (old cur acc : C3) (dt : ℝ) :
    imagPair cur (stepVector old cur acc dt) - imagPair old cur = dt^2*imagPair cur acc := by
  have k : secondDifferenceC3 old cur (stepVector old cur acc dt) =
      fun j => ((dt^2:ℝ):ℂ)*acc j := by
    funext j
    simp [secondDifferenceC3,stepVector]
    ring
  change phaseChargeLink _ _ - phaseChargeLink _ _ = _
  rw [phase_charge_link_difference,k,imagPair_scale_right]

def qPsi (p : State Site × State Site) (i : Site) :=
  imagPair (p.1.psi i) (p.2.psi i)

def qChi (p : State Site × State Site) (i : Site) :=
  imagPair (p.1.chi i) (p.2.chi i)

theorem transfer (x : History) (dt : ℝ) (live : Clump.Free grid dt x) (n : ℕ) (i : Site) :
    qPsi (x (n+1)) i - qPsi (x n) i = dt^2*influx (x n).2 i ∧
    qChi (x (n+1)) i - qChi (x n) i = dt^2*(influx (x n).2 i -
      2*imagPair ((x n).2.chi i) (chiSpringResponse grid (x n).2 i)) := by
  rw [live n]
  simp only [qPsi,qChi,push,link_change]
  have h := reciprocal ((x n).2.psi i) ((x n).2.chi i) (areaResponse grid (x n).2 i)
    (chiSpringResponse grid (x n).2 i) (density ((x n).2.psi i)+radialCoefficient (x n).2 i)
    (2/chi0^2) (localS (x n).2 i)
  change imagPair _ (chiAcceleration grid (x n).2 i) =
    imagPair _ (psiAcceleration grid (x n).2 i) - _ at h
  rw [h,Clump.inflow]
  exact ⟨rfl,rfl⟩

theorem charged_jump (x : History) (dt : ℝ) (live : Clump.Free grid dt x)
    (c : C3) (old : ∀ i, (x 0).1.chi i = c) (now : ∀ i, (x 0).2.chi i = c) (i : Site) :
    imagPair c ((x 1).2.chi i) = dt^2*influx (x 0).2 i := by
  have eq : chiSpringResponse grid (x 0).2 i = fun _ => 0 := by
    funext j
    simp [chiSpringResponse,c19Response,now]
  have k := (transfer x dt live 0 i).2
  have l : (x 1).1 = (x 0).2 := congrArg Prod.fst (live 0)
  simp only [qChi,l,old,now,eq,imagPair_self] at k
  simpa [imagPair] using k

theorem positive_edge (v : Site → C3) (i : Site) (d : C19Neighbor)
    (hd : 6 ≤ d.val) (h : v i ≠ v (grid.neighbor i d)) : 0 < shell false grid v := by
  have w (j : C19Neighbor) : 0 ≤ weight false j := by
    unfold weight
    split
    · exact positive_weight j
    · exact le_rfl
  have nz : 0 < density (difference (v i) (v (grid.neighbor i d))) := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hj))⟩
  unfold shell
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun j _ => mul_nonneg (w j) (positive_density _))
  refine ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun j _ =>
    mul_nonneg (w j) (positive_density _)) ⟨d,Finset.mem_univ _,?_⟩⟩
  simpa [weight,c19Weight,Nat.not_lt.mpr hd] using nz

theorem spring_on (x : History) (dt : ℝ) (live : Clump.Free grid dt x)
    (ht : 0 < dt) (c : C3) (old : ∀ i, (x 0).1.chi i = c) (now : ∀ i, (x 0).2.chi i = c)
    (i : Site) (d : C19Neighbor) (hd : 6 ≤ d.val)
    (h : influx (x 0).2 i ≠ influx (x 0).2 (grid.neighbor i d)) :
    shell false grid (x 0).2.chi = 0 ∧ 0 < shell false grid (x 1).2.chi := by
  refine ⟨by simp [shell,now,difference,density],positive_edge _ i d hd ?_⟩
  intro eq
  have k := congrArg (imagPair c) eq
  rw [charged_jump x dt live c old now,charged_jump x dt live c old now] at k
  exact h (mul_left_cancel₀ (by positivity : dt^2 ≠ 0) k)

end
end LeanDarkEnergy.EdgeEvolution
