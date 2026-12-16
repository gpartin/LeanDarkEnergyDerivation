import LeanDarkEnergy.ClumpExclusion

namespace LeanDarkEnergy.Clump
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.GeometryAudit LeanDarkEnergy.EnergyTransfer
open LeanDarkEnergy.NonuniformBudget LeanDarkEnergy.PopulationBound
open LeanDarkEnergy.BlochCarrierReduction LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.CollectiveResponse
noncomputable section
variable {S : Type} [Fintype S]

/-- The adjacent direction indices differ by a sign on just one axis.
For edges this pairing is different from reversal of a directed bond. -/
def mate (d : C19Neighbor) : C19Neighbor :=
  ⟨if d.val % 2 = 0 then d.val+1 else d.val-1, by split <;> omega⟩

theorem mate_twice (d : C19Neighbor) : mate (mate d) = d := by
  fin_cases d <;> rfl

theorem mate_weight (d : C19Neighbor) : c19Weight (mate d) = c19Weight d := by
  fin_cases d <;> rfl

def Paired (g : C19Lattice S) (w : S → C3) :=
  ∀ i d j, w (g.neighbor i (mate d)) j = -w (g.neighbor i d) j

omit [Fintype S] in
theorem eigen (g : C19Lattice S) (w : S → C3) (h : Paired g w) (i : S) :
    c19Response g w i = fun j => 24*w i j := by
  funext j
  let e : Equiv.Perm C19Neighbor := ⟨mate,mate,mate_twice,mate_twice⟩
  let f := fun d => (c19Weight d : ℂ)*w (g.neighbor i d) j
  have hf (d) : f (e d) = -f d := by
    change f (mate d) = _
    simp [f,mate_weight,h i d j]
  have hzero : ∑ d, f d = 0 := by
    have he := Equiv.sum_comp e f
    simp only [hf,Finset.sum_neg_distrib] at he
    linear_combination -he/2
  have hw : ∑ d, (c19Weight d : ℂ) = 24 := by
    norm_num [Fin.sum_univ_succ,c19Weight]
  unfold c19Response
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [hw,show (∑ d, (c19Weight d : ℂ)*w (g.neighbor i d) j) = 0 from hzero,sub_zero]

theorem paired_cost (g : C19Lattice S) (w : S → C3) (h : Paired g w) :
    cost g w = 48*total w := by
  have u (i : S) : realPair (w i) (c19Response g w i) = 24*density (w i) := by
    rw [eigen g w h]
    unfold realPair density
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  rw [← closed_gradient]
  simp_rw [u]
  rw [← Finset.mul_sum,total]
  ring

theorem transverse (r : ℝ) (p : C3) (h : p 0 = 0) :
    density (standardCross (axisChi r) p) = density p * r^2 := by
  simp [density,standardCross,axisChi,Fin.sum_univ_succ,h,Complex.normSq_apply]
  ring

theorem initial_cost (g : C19Lattice S) (q : State S) (r : ℝ)
    (h : Paired g (crossAreaField q)) (hc : ∀ i, q.chi i = axisChi r)
    (hp : ∀ i, q.psi i 0 = 0) :
    demand g q = (409/361)*r^2*total q.psi := by
  have hd : density (axisChi r) = r^2 := by
    simp [axisChi,density,Fin.sum_univ_succ,Complex.normSq_apply]
    ring
  have ht (i) : density (crossAreaField q i) = density (q.psi i)*r^2 := by
    rw [crossAreaField,hc,transverse r _ (hp i)]
  rw [demand,paired_cost g _ h]
  unfold load total
  simp only [ht,hc,hd,← Finset.sum_mul,chi0]
  ring

end
end LeanDarkEnergy.Clump
