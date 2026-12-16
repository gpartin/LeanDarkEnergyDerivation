import LeanDarkEnergy.RecoveryContrast

/-! Sufficient field-family criterion. The free fields, sensor validity
and endpoint inequalities are premises, not an existence assertion. -/
namespace LeanDarkEnergy.Station
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.SpatialRelease
open LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules Set
noncomputable section
set_option maxHeartbeats 1800000

structure Family where
  X : ℝ → WaveHistory
  dt : ℝ
  live : ∀ u, Clump.Free axial dt (X u)
  past : regular (fun u => (X u 0).1)
  present : regular (fun u => (X u 0).2)

namespace Family
variable (F : Family)
def atTime (t : ℕ) (u : ℝ) : Epoch := ⟨F.X u,F.dt,F.live u,t⟩

theorem smooth (n : ℕ) : regular (fun u => (F.X u n).1) ∧ regular (fun u => (F.X u n).2) := by
  induction n with
  | zero => exact ⟨F.past,F.present⟩
  | succ n ih =>
    have eq : (fun u => F.X u (n+1)) =
        (fun u => ((F.X u n).2,push axial F.dt (F.X u n).1 (F.X u n).2)) := by
      funext u
      exact F.live u n
    simp only [show ∀ u, F.X u (n+1) = ((F.X u n).2,push axial F.dt (F.X u n).1 (F.X u n).2)
      from congrFun eq]
    exact ⟨ih.2,regular_push axial F.dt _ _ ih.1 ih.2⟩

theorem contBeat (n : ℕ) (i : ℤ) :
    Continuous (fun u => (F.atTime n u).material i) := by
  have eq : (fun u => (F.atTime n u).material i) =
      fun u => star (beat ((F.X u n).2.psi i)) * beat ((F.X u (n+1)).2.psi i) := by
    funext u
    have w : (F.X u (n+1)).2.psi i =
        psiNext axial F.dt (F.X u n).1 (F.X u n).2 i := by
      rw [F.live u n]
      funext j
      simp only [push,LeanDarkEnergy.PopulationBound.stepVector,
        LeanDarkEnergy.BlochCarrierReduction.psiAcceleration,psiNext]
      ring
    rw [w]
    rfl
  rw [eq]
  have h (t : ℕ) := (F.smooth t).2.1 i
  unfold beat
  fun_prop

theorem contWave (n : ℕ) (i : ℤ) :
    Continuous (fun u => productAt (F.X u) n i) := by
  have h (t : ℕ) := (F.smooth t).2.2 i
  unfold productAt rayH helix
  fun_prop

def age (i : ℤ) (a b : ℕ) (u : ℝ) := ticks axial F.dt (F.X u) i a b
def color (t : ℕ) (i j : ℤ) (u : ℝ) :=
  deficit ((F.atTime t u).obs i) ((F.atTime t u).obs j)

theorem contAge (i : ℤ) (a b : ℕ) (D : Set ℝ)
    (pos : ∀ u ∈ D, ∀ n ∈ Finset.Ico a b, 0 < ((F.atTime n u).material i).im) :
    ContinuousOn (F.age i a b) D := by
  unfold age ticks
  apply continuousOn_finsetSum
  intro n hn
  exact Complex.continuousOn_arg.comp (F.contBeat n i).continuousOn
    (fun u hu => Or.inr (pos u hu n hn).ne')

theorem contFreq (t : ℕ) (i : ℤ) (D : Set ℝ)
    (ok : ∀ u ∈ D, (F.atTime t u).ready i) :
    ContinuousOn (fun u => frequency ((F.atTime t u).obs i)) D := by
  have light : ContinuousOn (fun u => ((F.atTime t u).obs i).line) D := by
    apply Complex.continuousOn_arg.comp (F.contWave t i).continuousOn
    intro u hu
    right
    change (productAt (F.X u) t i).im ≠ 0
    unfold productAt rayH
    rw [F.live u t]
    simp only [opticalProduct,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact (ok u hu).1.ne'
  have clock : ContinuousOn (fun u => ((F.atTime t u).obs i).clock) D := by
    apply ContinuousOn.congr (f := fun u => ((F.atTime t u).material i).arg)
    · exact Complex.continuousOn_arg.comp (F.contBeat t i).continuousOn
        (fun u hu => Or.inl (ok u hu).2.2.1)
    · exact fun u hu => ((F.atTime t u).phase i (ok u hu)).2.1
  exact light.div clock (fun u hu => ((F.atTime t u).phase i (ok u hu)).2.2.1.ne')

theorem contColor (t : ℕ) (i j : ℤ) (D : Set ℝ)
    (hi : ∀ u ∈ D, (F.atTime t u).ready i) (hj : ∀ u ∈ D, (F.atTime t u).ready j) :
    ContinuousOn (F.color t i j) D := by
  apply continuousOn_const.sub ((F.contFreq t j D hj).div (F.contFreq t i D hi) ?_)
  intro u hu
  have v := ((F.atTime t u).phase i (hi u hu)).2.2
  exact (div_pos v.2.1 v.1).ne'

/-- Sufficient inequalities for a single parameter. Detector clocks are
matched at the reception epoch. The third clock measures elapsed phase
between the marked events, independently of the optical line. -/
structure Checks (t a b : ℕ) (i j k clock : ℤ) (u : ℝ) : Prop where
  ref : (F.atTime t u).ready i
  near : (F.atTime t u).ready j
  far : (F.atTime t u).ready k
  syncN : ((F.atTime t u).material i).arg = ((F.atTime t u).material j).arg
  syncF : ((F.atTime t u).material j).arg = ((F.atTime t u).material k).arg
  first : (F.atTime t u).driven i j
  second : (F.atTime t u).driven j k
  band : 10*((F.atTime t u).lag k - (F.atTime t u).lag i) ≤
    Real.pi/2 - Real.arctan ((F.atTime t u).lag i)
  running : ∀ n ∈ Finset.Ico a t, 0 < ((F.atTime n u).material clock).im

/-- The claim has no supplied age, redshift, rate scale or fitted H. -/
def inferred (t a b : ℕ) (i j k clock : ℤ) (u : ℝ) : Prop :=
  let R := (F.atTime t u).obs i
  let N := (F.atTime t u).obs j
  let B := (F.atTime t u).obs k
  let x := F.color t i j u
  let y := F.color t i k u
  let d := F.age clock b t u
  let e := F.age clock a b u
  0 < redshift R N ∧ redshift R N < redshift R B ∧
    (0 < (y-x)/e ∧ (y-x)/e < x/d) ∧
    ∃ H, fitsBoth x y d e (6/19) H ∧
      ∀ n G, n ∈ Icc (0:ℝ) 1 → fitsBoth x y d e n G → n = 6/19

/-- Field-family reduction. The premises about the two endpoints and
the validity of the family are substantive and must be proved separately.
This theorem cannot identify the physical origin of the marked events. -/
theorem inference {t a b : ℕ} {i j k clock : ℤ} {l r : ℝ}
    (ab : a < b) (bt : b < t) (lr : l ≤ r)
    (h : ∀ u ∈ Icc l r, F.Checks t a b i j k clock u)
    (left : F.age clock a b l * F.color t i j l ≤
      F.age clock b t l * (F.color t i k l - F.color t i j l))
    (right : 20*F.age clock b t r * (F.color t i k r - F.color t i j r) ≤
      19*F.age clock a b r * F.color t i j r) :
    ∃ u ∈ Icc l r, F.inferred t a b i j k clock u := by
  have cx := F.contColor t i j (Icc l r) (fun u v => (h u v).ref) (fun u v => (h u v).near)
  have cy := F.contColor t i k (Icc l r) (fun u v => (h u v).ref) (fun u v => (h u v).far)
  have cd := F.contAge clock b t (Icc l r) (fun u v n hn =>
    (h u v).running n (Finset.mem_Ico.mpr
      ⟨ab.le.trans (Finset.mem_Ico.mp hn).1,(Finset.mem_Ico.mp hn).2⟩))
  have ce := F.contAge clock a b (Icc l r) (fun u v n hn =>
    (h u v).running n (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hn).1,(Finset.mem_Ico.mp hn).2.trans bt⟩))
  have ok (u : ℝ) (v : u ∈ Icc l r) :
      0 < F.color t i j u ∧ F.color t i j u < F.color t i k u ∧
      F.color t i k u ≤ 0.1 ∧ 0 < F.age clock b t u ∧ 0 < F.age clock a b u := by
    have p := h u v
    obtain ⟨hx,hy,hz⟩ := (F.atTime t u).colors p.ref p.near p.far p.syncN p.syncF
      p.first p.second p.band
    have d := materialAges (F.live u) clock ab bt p.running 1 0 one_pos
    simp only [zero_add,one_mul,ageFromFields (F.live u) clock ab.le,
      ageFromFields (F.live u) clock bt.le] at d
    exact ⟨hx,hy,hz,d.1,d.2.1⟩
  obtain ⟨u,v,A,B⟩ := rateCrossing lr _ _ _ _ cx cy cd ce ok left right
  have p := h u v
  let E := F.atTime t u
  have vn := (E.phase j p.near).2.2
  have vf := (E.phase k p.far).2.2
  have vr := (E.phase i p.ref).2.2
  have pn : 0 < frequency (E.obs j) := div_pos vn.2.1 vn.1
  have pf : 0 < frequency (E.obs k) := div_pos vf.2.1 vf.1
  have pr : 0 < frequency (E.obs i) := div_pos vr.2.1 vr.1
  refine ⟨u,v,?_,?_,A,B⟩
  · exact sub_pos.mpr ((one_lt_div pn).mpr (E.ordered p.ref p.near p.syncN p.first))
  · exact sub_lt_sub_right (div_lt_div_of_pos_left pr pf (E.ordered p.near p.far p.syncF p.second)) _

end Family
end
end LeanDarkEnergy.Station
