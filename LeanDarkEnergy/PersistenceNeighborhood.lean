import LeanDarkEnergy.PersistentShare

/-! Strict failure persists under small continuous perturbations of
the initial layers. The tolerance is existential and can depend on N. -/
namespace LeanDarkEnergy.Persistence
open LeanDarkEnergy.QuarterCell LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.FaceFamily
open LeanDarkEnergy.FaceNeighborhood LeanDarkEnergy.RelaxationWindow
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.IntervalCapacity
open Filter Topology
noncomputable section
variable {dt : ℝ} {r : ℕ → ℝ} {z : ℕ → ℂ} {N : ℕ}

def rms (s : State Site) := Real.sqrt (total s.chi / PreparedSplit.count)

theorem rms_sample (r : ℕ → ℝ) (z : ℕ → ℂ) (n : ℕ) (h : 0 ≤ r n) :
    rms (sample r z n) = r n := by
  rw [rms,sample,← PreparedSplit.identify,LiveResponse.sum_radius,
    mul_div_cancel_left₀ _ PreparedSplit.count_pos.ne', Real.sqrt_sq h]

theorem cont_rms (s : ℝ → State Site) (h : regular s) :
    Continuous (fun e => rms (s e)) := by
  have hc : Continuous (fun e => total (s e).chi) :=
    continuous_finsetSum _ fun i _ => cont_density _ (h.2 i)
  exact (hc.div_const _).sqrt

def running (dt : ℝ) (x : ℝ → History) :=
  ∀ e n, x e (n+1) = ((x e n).2, push grid dt (x e n).1 (x e n).2)

theorem smooth (x : ℝ → History) (run : running dt x)
    (a : regular (fun e => (x e 0).1)) (b : regular (fun e => (x e 0).2))
    (n : ℕ) :
    regular (fun e => (x e n).1) ∧ regular (fun e => (x e n).2) := by
  induction n with
  | zero => exact ⟨a,b⟩
  | succ n ih =>
    simp only [show ∀ e, x e (n+1) = ((x e n).2, push grid dt (x e n).1 (x e n).2) from fun e => run e n]
    exact ⟨ih.2,regular_push grid dt _ _ ih.1 ih.2⟩

theorem robust (tr : Trial dt r N) (nz : ∀ n, z (n+1) ≠ 0)
    (x : ℝ → History) (run : running dt x) (center : x 0 = trace r z)
    (a : regular (fun e => (x e 0).1)) (b : regular (fun e => (x e 0).2)) :
    ∀ᶠ e : ℝ in 𝓝 0,
      (∀ i < N, dominant (x e i).2 ∧ 0 < well (x e i).2 ∧
        rms (x e i).2 < rms (x e 0).2 + (19-rms (x e 0).2)/4) ∧
      ¬ within dt (x e) N ∧
      ¬ (∀ i < N, window dt (x e) (i+1) = 13/19) := by
  have ht : 0 < dt := by linarith [tr.fine]
  have reg := smooth x run a b
  have live (n : ℕ) : sample r z (n+2) =
      push grid dt (sample r z n) (sample r z (n+1)) := by
    have eq := run 0 n
    rw [center] at eq
    exact congrArg Prod.snd eq
  have hf := from_native dt r z live nz
  have hall : ∀ᶠ e : ℝ in 𝓝 0, ∀ i : Fin N,
      dominant (x e i.val).2 ∧ 0 < well (x e i.val).2 ∧
      rms (x e i.val).2 < rms (x e 0).2 + (19-rms (x e 0).2)/4 := by
    rw [Filter.eventually_all]
    intro i
    have h0 : 0 ≤ r 1 := by linarith [tr.start]
    have hr : 0 < r (i.val+1) := by linarith [tr.start,(tr.prior i.val i.isLt).1]
    have pos : 0 < well (x 0 i.val).2 := by rw [center]; exact positive_well tr z i.isLt
    have less : rms (x 0 i.val).2 < rms (x 0 0).2 + (19-rms (x 0 0).2)/4 := by
      rw [center,trace,trace]
      dsimp only
      rw [rms_sample r z _ hr.le,rms_sample r z _ h0]
      exact (tr.prior i.val i.isLt).2
    have face : faces (x 0 i.val).2 := by
      rw [center]
      have hp := Complex.normSq_pos.mpr (nz i.val)
      constructor
      · intro j axis d hd ha
        simp only [trace,sample]
        rw [PreparedSplit.flow,TransportSplit.positive_face_quarter axis d hd ha,
          GeometryAudit.face_neighbor_weight d hd,chi0]
        positivity
      · intro j d hd
        simp only [trace,sample,PreparedSplit.flow,TransportSplit.edge_quarter_real d hd]
        ring
    have cr := cont_rms (fun e => (x e 0).2) b
    have cs := cont_rms (fun e => (x e i.val).2) (reg i.val).2
    have cp : Continuous (fun e => rms (x e 0).2 + (19-rms (x e 0).2)/4) := by
      fun_prop
    exact (nearby_flow _ (reg i.val).2 face).and
      (((cont_well _ (reg i.val).2).continuousAt.eventually (lt_mem_nhds pos)).and
        (cs.continuousAt.eventually_lt cp.continuousAt less))
  have fail := no_band tr hf
  unfold within at fail
  simp only [not_forall] at fail
  obtain ⟨j,hj,bad⟩ := fail
  have ci (k : ℕ) : Continuous (fun e => inc (x e k)) :=
    cont_inc _ (reg k).1 (reg k).2
  have cw : Continuous (fun e => well (x e j).2) := cont_well _ (reg j).2
  have wp : 0 < well (x 0 j).2 := by rw [center]; exact positive_well tr z hj
  have cm : ContinuousAt (fun e => stepData dt (x e j) (x e (j+1))) 0 :=
    ((ci _).sub (ci _)).continuousAt.div (continuous_const.mul cw).continuousAt (by positivity)
  have outside : stepData dt (x 0 j) (x 0 (j+1)) ∈ (Set.Icc (67/100 : ℝ) (70/100))ᶜ := by
    rw [center]
    exact bad
  filter_upwards [hall,cm.eventually (isClosed_Icc.isOpen_compl.mem_nhds outside)] with e all out
  refine ⟨fun i hi => all ⟨i,hi⟩,fun h => out (h j hj),?_⟩
  intro h
  have k := (every_prefix _ _ _ ht N (fun i hi => (all ⟨i,hi⟩).2.1)).mp h j hj
  apply out
  rw [k]
  constructor <;> norm_num

end
end LeanDarkEnergy.Persistence
