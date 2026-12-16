import LeanDarkEnergy.PersistenceNeighborhood
import LeanDarkEnergy.PsiPhaseCurrent

namespace LeanDarkEnergy.Clump
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.GeometryAudit LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.CollectiveResponse
noncomputable section
variable {S : Type} [Fintype S]

def charge (p : State S × State S) := ∑ i, imagPair (p.1.psi i) (p.2.psi i)
def selfCost (q : State S) := ∑ i, density (q.psi i) ^ 2
def slope (p : State S × State S) := total p.2.psi - total p.1.psi
def Free (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S) :=
  ∀ n, x (n+1) = ((x n).2, push g dt (x n).1 (x n).2)

theorem pairing (p c G : C3) (a b : ℝ) :
    let F : C3 := fun j => -(a:ℂ)*p j - (b:ℂ)*standardCross G (c3Conj c) j
    realPair p F = -a*density p - b*realPair (standardCross c p) G ∧
    imagPair p F = -b*imagPair (standardCross c p) G := by
  dsimp only
  constructor <;>
    simp [realPair,imagPair,density,Fin.sum_univ_succ,standardCross,c3Conj,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;> ring

omit [Fintype S] in
theorem imag_gather (g : C19Lattice S) (w : S → C3) (i : S) :
    imagPair (w i) (c19Response g w i) =
      ∑ d, c19Weight d * (imagPair (w i) (w i) - imagPair (w i) (w (g.neighbor i d))) := by
  unfold imagPair c19Response
  simp only [Finset.mul_sum,Complex.im_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_im,Complex.mul_re]
  ring

omit [Fintype S] in
theorem inflow (g : C19Lattice S) (q : State S) (i : S) :
    imagPair (q.psi i) (psiAcceleration g q i) =
      ∑ d, phaseInflow (c19Weight d) (crossAreaField q i) (crossAreaField q (g.neighbor i d)) := by
  unfold psiAcceleration
  rw [(pairing (q.psi i) (q.chi i) (areaResponse g q i) (localS q i) (2/chi0^2)).2]
  change -(2/chi0^2)*imagPair (crossAreaField q i) (c19Response g (crossAreaField q) i) = _
  rw [imag_gather, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [imagPair_self,phaseInflow]
  ring

theorem conserved (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S)
    (live : Free g dt x) (n : ℕ) : charge (x n) = charge (x 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih,live n,← sub_eq_zero]
    have h := closed_lattice_total_phase_inflow_zero g (crossAreaField (x n).2)
    rw [Fintype.sum_prod_type] at h
    rw [← mul_zero (dt^2),← h, Finset.mul_sum]
    unfold charge
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    let p := (x n).1.psi i
    let q := (x n).2.psi i
    let f := psiAcceleration g (x n).2 i
    change phaseChargeLink q (stepVector p q f dt) - phaseChargeLink p q = _
    rw [phase_charge_link_difference]
    have hs : secondDifferenceC3 p q (stepVector p q f dt) =
        fun j => ((dt^2:ℝ):ℂ)*f j := by
      funext j
      simp [secondDifferenceC3,stepVector]
      ring
    rw [hs,imagPair_scale_right,← inflow]

theorem psi_work (g : C19Lattice S) (q : State S) :
    (∑ i, realPair (q.psi i) (psiAcceleration g q i)) = -(selfCost q + demand g q) := by
  have h (i : S) : realPair (q.psi i) (psiAcceleration g q i) =
      -(density (q.psi i)^2) - density (q.psi i)*density (q.chi i) -
      (2/chi0^2)*realPair (crossAreaField q i) (c19Response g (crossAreaField q) i) := by
    unfold psiAcceleration
    rw [(pairing (q.psi i) (q.chi i) (areaResponse g q i) (localS q i) (2/chi0^2)).1]
    unfold localS areaResponse crossAreaField
    ring
  simp_rw [h]
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  unfold selfCost demand load
  rw [← closed_gradient]
  ring

theorem psi_balance (g : C19Lattice S) (dt : ℝ) (p : State S × State S) :
    let t := push g dt p.1 p.2
    slope (p.2,t) - slope p = move p.2.psi t.psi + move p.2.psi p.1.psi -
      2*dt^2*(selfCost p.2 + demand g p.2) := by
  dsimp only [slope]
  rw [show ∀ a b c : ℝ, a-b-(b-c)=a-2*b+c by intros; ring,
      sub_eq_add_neg _ (2*dt^2*_ ), ← mul_neg (2*dt^2), ← psi_work]
  unfold total move
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact centered_density _ _ _ _

end
end LeanDarkEnergy.Clump
