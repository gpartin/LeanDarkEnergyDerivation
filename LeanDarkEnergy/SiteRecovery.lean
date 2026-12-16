import LeanDarkEnergy.SlabRecovery

namespace LeanDarkEnergy.Slab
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
open LeanDarkEnergy.Regional LeanDarkEnergy.PopulationBound LeanDarkEnergy.Stored
open LeanDarkEnergy.EnergyTransfer LeanDarkEnergy.GeometryAudit
open scoped Classical
open Complex (normSq)

def radiusAt (q : Layer) (i : Site) := Real.sqrt (density (q.chi i))

def rises (N : ℕ) (p : Pair) :=
  ∀ i : Site, let r := fun n => radiusAt (runFrom p n).2 i
              let G := 19 - r 0
              0 < G ∧ G/1024 < r N - r 0 ∧ r N - r 0 < G/7 ∧
              ∀ n < N, r n < r (n+1) ∧ 3*((N:ℝ)+1)*(r (n+1)-r n) < G

theorem base_rise {d : ℝ} {N : ℕ} (h : Horizon d N) : rises N (trace d 0) := by
  unfold rises
  rw [same_run _ (native_step h)]
  intro i
  have k (n : ℕ) (hn : n ≤ N) : radiusAt (trace d n).2 i = Persistence.rms (trace d n).2 := by
    rw [radius_readout h _ hn]
    have r := (SlowWindow.floor d _ h.small h.upper (range_y h n hn).1 (range_y h n hn).2).1
    have pos : 0 ≤ radius d (track d n).y := by unfold radius; linarith
    change Real.sqrt (density (axisChi (radius d (track d n).y))) = _
    rw [density_axisChi,Real.sqrt_sq pos]
    unfold radius gap
    ring
  have a := (reference_ok h 1 (by norm_num)).1
  rw [same_run _ (native_step h)] at a
  dsimp only
  rw [k 0 (by omega),k N le_rfl]
  refine ⟨a.1,a.2.2.2.1,a.2.2.2.2,fun n hn => ?_⟩
  rw [k n hn.le,k (n+1) hn]
  exact (a.2.2.1 n hn).2

theorem rises_open {N : ℕ} (f : ℝ → Pair) (hf : smoothPair f) (a : rises N (f 0)) :
    ∀ᶠ t in 𝓝 (0:ℝ), rises N (f t) := by
  unfold rises
  rw [Filter.eventually_all]
  intro i
  let r := fun n t => radiusAt (runFrom (f t) n).2 i
  have c (n : ℕ) : Continuous (r n) :=
    (cont_density _ ((forward_curve f hf n).2.2 i)).sqrt
  have g : Continuous (fun t => 19 - r 0 t) := continuous_const.sub (c 0)
  have d := (c N).sub (c 0)
  have w : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j : Fin N,
      r j.val t < r (j.val+1) t ∧
      3*((N:ℝ)+1)*(r (j.val+1) t-r j.val t) < 19 - r 0 t := by
    rw [Filter.eventually_all]
    intro j
    have u := (a i).2.2.2 j.val j.isLt
    exact ((c j.val).continuousAt.eventually_lt (c _).continuousAt u.1).and
      ((continuous_const.mul ((c _).sub (c j.val))).continuousAt.eventually_lt g.continuousAt u.2)
  exact ((g.continuousAt.eventually (lt_mem_nhds (a i).1)).and
    (((g.div_const _).continuousAt.eventually_lt d.continuousAt (a i).2.1).and
      ((d.continuousAt.eventually_lt (g.div_const _).continuousAt (a i).2.2.1).and w))).mono
    fun _ h => ⟨h.1,h.2.1,h.2.2.1,fun n hn => h.2.2.2 ⟨n,hn⟩⟩

end
end LeanDarkEnergy.Slab
