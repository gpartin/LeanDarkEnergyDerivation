import LeanDarkEnergy.ColorTest

/-! Matched local emissions and elapsed ages in the active detector convention.
No assumption of a periodic universe or of a common received frequency. -/
namespace LeanDarkEnergy.Station
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.PopulationBound LeanDarkEnergy.SpatialRelease
noncomputable section
variable {S : Type} {g : C19Lattice S} {dt : ℝ} {x : ℕ → State S × State S}

/-- A preparation condition on the fields alone. Only the central previous
values and the current C19 patch enter the two phase increments. -/
def samePatch (g : C19Lattice S) (o q : State S) (i : S) (u v : State S) (j : S) :=
  o.psi i = u.psi j ∧ o.chi i = u.chi j ∧ q.psi i = v.psi j ∧ q.chi i = v.chi j ∧
  ∀ d, q.psi (g.neighbor i d) = v.psi (g.neighbor j d) ∧
    q.chi (g.neighbor i d) = v.chi (g.neighbor j d)

/-- Source standard at arbitrary emission events. Unlike global repetition,
matching the launch patches places no symmetry condition on the path. -/
theorem sourcePair (live : Clump.Free g dt x) (a b : ℕ) (i j : S)
    (patch : samePatch g (x a).1 (x a).2 i (x b).1 (x b).2 j) :
    (record g i x a).line = (record g j x b).line ∧
    (record g i x a).clock = (record g j x b).clock ∧
    frequency (record g i x a) = frequency (record g j x b) := by
  obtain ⟨p,c,r,s,h⟩ := patch
  have ar : areaResponse g (x a).2 i = areaResponse g (x b).2 j := by
    funext k
    simp only [areaResponse,c19Response,crossAreaField,r,s,fun d => (h d).1,fun d => (h d).2]
  rw [free_record g i dt x live,free_record g j dt x live]
  have hp : (push g dt (x a).1 (x a).2).psi i = (push g dt (x b).1 (x b).2).psi j := by
    funext k
    simp only [push,stepVector,psiAcceleration,ar,localS,p,r,s]
  have hc : (push g dt (x a).1 (x a).2).chi i = (push g dt (x b).1 (x b).2).chi j := by
    funext k
    simp only [push,stepVector,chiAcceleration,ar,radialCoefficient,chiSpringResponse,
      c19Response,c,r,s,fun d => (h d).2]
  simp only [frequency,sample,hp,hc,r,s,and_self]

/-- Age is the unwrapped material phase. The common calibration cancels. -/
def ticks (g : C19Lattice S) (dt : ℝ) (x : ℕ → State S × State S)
    (i : S) (a b : ℕ) :=
  ∑ n ∈ Finset.Ico a b, (clockProduct g dt (x n).1 (x n).2 i).arg

theorem ageFromFields (live : Clump.Free g dt x) (i : S) {a b : ℕ} (ab : a ≤ b) :
    (collect (record g i x) 0 b).clock - (collect (record g i x) 0 a).clock =
      ticks g dt x i a b := by
  have eq : (collect (record g i x) a b).clock = ticks g dt x i a b := by
    simp only [collect,ticks,free_record g i dt x live,clockProjection]
  rw [← eq,sub_eq_iff_eq_add,add_comm]
  exact (Finset.sum_Ico_consecutive (fun n => (record g i x n).clock) (Nat.zero_le a) ab).symm

theorem materialAges (live : Clump.Free g dt x) (i : S) {a b c : ℕ}
    (ab : a < b) (bc : b < c)
    (adv : ∀ n ∈ Finset.Ico a c, 0 < (clockProduct g dt (x n).1 (x n).2 i).im)
    (s offset : ℝ) (hs : 0 < s) :
    let age := fun t => offset + s * (collect (record g i x) 0 t).clock
    0 < age c - age b ∧ 0 < age b - age a ∧
      (age b - age a) / (age c - age b) = ticks g dt x i a b / ticks g dt x i b c := by
  have pos (j k : ℕ) (aj : a ≤ j) (jk : j < k) (kc : k ≤ c) :
      0 < ticks g dt x i j k := by
    apply Finset.sum_pos _ ⟨j,Finset.mem_Ico.mpr ⟨le_rfl,jk⟩⟩
    intro n hn
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hn
    have p := adv n (Finset.mem_Ico.mpr ⟨aj.trans l,r.trans_le kc⟩)
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr p.le)
      (fun hz => p.ne' (Complex.arg_eq_zero_iff.mp hz.symm).2)
  dsimp only
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,
      ageFromFields live i bc.le,ageFromFields live i ab.le]
  exact ⟨mul_pos hs (pos b c ab.le bc le_rfl),mul_pos hs (pos a b le_rfl ab bc.le),
    mul_div_mul_left _ _ hs.ne'⟩

end
end LeanDarkEnergy.Station
