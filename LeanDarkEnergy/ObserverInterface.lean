import LeanDarkEnergy.NativeReadout
import LeanDarkEnergy.TwoIntervals

namespace LeanDarkEnergy.Line.Enclose.Rules
open LeanDarkEnergy.Station LeanDarkEnergy.V37Substrate LeanDarkEnergy.SpatialRelease
open Set
noncomputable section

open LeanDarkEnergy.BlochCarrierReduction

/-- The exact balanced axial family alone cannot supply a material clock
at the detector, and its local restoring coefficient is zero. -/
theorem balancedLimit (r k : ℝ) (z : ℂ) (i : ℤ) (o n : State ℤ)
    (bal : r^2 + Complex.normSq z = chi0^2) :
    let q := plane r (carrier k z)
    radialCoefficient q i = 0 ∧ (sample axial i o q n).clock = 0 ∧
      ¬ valid (sample axial i o q n) := by
  have h : (sample axial i o (plane r (carrier k z)) n).clock = 0 := by
    simp [sample,delta,beat,plane]
  exact ⟨by simp [radialCoefficient,plane_balance,bal],h,fun v => (lt_irrefl 0) (v.1.trans_eq h)⟩

/-- Initial data only. Below balance, one can populate both beat channels
at every site and retain a strictly outward LOCAL radial coefficient.
This neither suppresses bond forces nor proves persistence or phase drift. -/
theorem occupiedLayer (r k : ℝ) (z : ℂ) (nz : z ≠ 0)
    (low : r^2 + Complex.normSq z < chi0^2) :
    ∃ q : State ℤ, q.chi = (plane r (carrier k z)).chi ∧ ∀ i,
      helix (q.chi i) = carrier k z i ∧ helix (q.chi i) ≠ 0 ∧
      beat (q.psi i) ≠ 0 ∧ loadTerm q i < 0 := by
  let w := 3 * (r^2 + Complex.normSq z - chi0^2)^5 / chi0^8
  have neg : w < 0 := by
    have v := pow_pos (sub_pos.mpr low) 5
    have p : (r^2 + Complex.normSq z - chi0^2)^5 < 0 := by linarith only [v]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) p) (by norm_num [chi0])
  let b := Real.sqrt (-w/4)
  have bp : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have sq : b^2 = -w/4 := Real.sq_sqrt (by linarith)
  let q : State ℤ := ⟨fun _ => ![(b:ℂ),(b:ℂ),0],(plane r (carrier k z)).chi⟩
  refine ⟨q,rfl,fun i => ?_⟩
  have wave : helix (q.chi i) = carrier k z i := by
    apply Complex.ext <;> simp [helix,q,plane,circular]
  have bw : (b:ℂ) ≠ 0 := by exact_mod_cast bp.ne'
  have well : radialCoefficient q i = w := by
    change 3 * (density ((plane r (carrier k z)).chi i) - chi0^2)^5 / chi0^8 = w
    rw [plane_balance]
  have rho : density (q.psi i) = 2*b^2 := by
    simp [density,q,Fin.sum_univ_succ,Complex.normSq_apply,pow_two]
    ring
  refine ⟨wave,by rw [wave]; exact mul_ne_zero (Complex.exp_ne_zero _) nz,?_,?_⟩
  · simp [beat,q,bw]
  · rw [loadTerm,well,rho,sq]
    linarith

attribute [local irreducible] push opticalBase radialPart clockProduct

/-- The two sums must be taken before division. This identity holds on
every such interval of any free history. It does not construct a history. -/
theorem windowRule {S : Type} (g : C19Lattice S) (dt : ℝ) (i : S)
    (x : ℕ → State S × State S) (free : LeanDarkEnergy.Clump.Free g dt x)
    (a b : ℕ) :
    frequency (collect (record g i x) a b) =
      (∑ n ∈ Finset.Ico a b, (opticalBase g dt (x n).1 (x n).2 i -
        (radialPart dt (x n).2 i : ℂ)).arg) /
      (∑ n ∈ Finset.Ico a b, (clockProduct g dt (x n).1 (x n).2 i).arg) := by
  have hline : (∑ n ∈ Finset.Ico a b,
      (sample g i (x n).1 (x n).2 (push g dt (x n).1 (x n).2)).line) =
      (∑ n ∈ Finset.Ico a b, (opticalBase g dt (x n).1 (x n).2 i -
        (radialPart dt (x n).2 i : ℂ)).arg) := by
    apply Finset.sum_congr rfl
    intro n _
    simp only [sample,delta,opticalProduct]
  unfold frequency collect
  simp only [free_record g i dt x free,clockProjection,hline]

def deficit (ref obs : Sample) := 1 - frequency obs / frequency ref

/-- Age differences are read from the time tags at one reception epoch.
The scales of all sent timestamps must be comparable. -/
def ageGap (s t : Stamp) (epoch : ℝ) := stampAge s epoch - stampAge t epoch

/-- Explicit interface to native existence. The common source standard,
direction of receipt and fidelity of age tags are physical obligations
on any proposed use of these measurements. -/
theorem observedRule (ref near far : Sample) (s t u : Stamp) (epoch m : ℝ)
    (hm : m ∈ Icc (0:ℝ) (1/3))
    (vr : valid ref) (vn : valid near) (vf : valid far)
    (lower : frequency far < frequency near) (upper : frequency near < frequency ref)
    (band : deficit ref far ≤ 0.1)
    (recent : 0 < ageGap s t epoch) (earlier : 0 < ageGap t u epoch) :
    let x := deficit ref near
    let y := deficit ref far
    let d := ageGap s t epoch
    let e := ageGap t u epoch
    0 < redshift ref near ∧ redshift ref near < redshift ref far ∧
    (e / d = span m x y / span m 0 x ↔
      (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
      ∃ H, fitsBoth x y d e m H ∧
        ∀ n G, n ∈ Icc (0:ℝ) 1 → fitsBoth x y d e n G → n = m) := by
  have r : 0 < frequency ref := div_pos vr.2.1 vr.1
  have n : 0 < frequency near := div_pos vn.2.1 vn.1
  have f : 0 < frequency far := div_pos vf.2.1 vf.1
  have l : 0 < deficit ref near := sub_pos.mpr ((div_lt_one r).mpr upper)
  have p : deficit ref near < deficit ref far :=
    sub_lt_sub_left (div_lt_div_of_pos_right lower r) _
  have pos := positive (m:=m) ⟨hm.1,by linarith [hm.2]⟩ le_rfl l (p.le.trans band)
  refine ⟨sub_pos.mpr ((one_lt_div n).mpr upper),
    sub_lt_sub_right (div_lt_div_of_pos_left r f lower) _,?_⟩
  rw [← oneCondition hm l p band recent earlier,div_eq_div_iff recent.ne' pos.ne',
    gap,sub_eq_zero,mul_comm (span m (deficit ref near) (deficit ref far))]

end
end LeanDarkEnergy.Line.Enclose.Rules
