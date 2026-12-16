import LeanDarkEnergy.CollectiveResponse

/-! Resolve the weak-load limit without dividing by a vanishing density.
d = t^2, the native Psi amplitude is t^5 times the rescaled amplitude.
The extended recurrence at zero is used only in the continuity proof. -/
namespace LeanDarkEnergy.ScaledCarrier
open LeanDarkEnergy.SlowRelease LeanDarkEnergy.FlatZoom
open LeanDarkEnergy.BalancedCarrier LeanDarkEnergy.V37Substrate
open Complex (normSq)
noncomputable section

def scaledLoad (z : ℂ) := normSq z * spatialFactor 24 / (3*19^2)
def lift (t : ℝ) (q : Orbit) : Orbit :=
  ⟨(t:ℂ)^5*q.z,(t:ℂ)^5*q.old,q.y,q.v⟩

def advance (dt t : ℝ) (q : Orbit) : Orbit :=
  let w : ℝ := 2-dt^2*carrierFrequencySq (radius (t^2) q.y) (t^10*normSq q.z) 24
  let v := q.v+scale dt (t^2)*drive (t^2) q.y (scaledLoad q.z)
  ⟨(w:ℂ)*q.z-q.old,q.z,q.y-v,v⟩

def orbit (dt : ℝ) (u : ℂ) (a t : ℝ) : ℕ → Orbit
  | 0 => ⟨a,u*a,1,0⟩
  | n+1 => advance dt t (orbit dt u a t n)

theorem norm_lift (t : ℝ) (q : Orbit) :
    normSq (lift t q).z = t^10 * normSq q.z := by
  simp only [lift,map_mul,map_pow,Complex.normSq_ofReal]
  ring

theorem commute (dt t : ℝ) (ht : 0 < t) (q : Orbit) :
    lift t (advance dt t q) = next dt (t^2) (lift t q) := by
  have hl : load (t^2) (lift t q).z = scaledLoad q.z := by
    rw [load,norm_lift,scaledLoad]
    field_simp
  simp only [advance,next,phaseStep,kick,hl,norm_lift]
  simp only [lift,Orbit.mk.injEq]
  and_intros <;> first | trivial | ring

theorem conjugacy (dt t : ℝ) (ht : 0 < t) (u : ℂ) (a : ℝ) (n : ℕ) :
    run dt (t^2) u (t^5*a) n = lift t (orbit dt u a t n) := by
  induction n with
  | zero => simp [run,lift,orbit]; ring
  | succ n ih => rw [run,ih,orbit,commute dt t ht]

theorem regular (dt : ℝ) (u : ℂ) (a : ℝ) (n : ℕ) :
    Continuous (fun t => (orbit dt u a t n).z) ∧
    Continuous (fun t => (orbit dt u a t n).old) ∧
    Continuous (fun t => (orbit dt u a t n).y) ∧
    Continuous (fun t => (orbit dt u a t n).v) := by
  induction n with
  | zero => simp only [orbit]; and_intros <;> fun_prop
  | succ n ih =>
    obtain ⟨hz,ho,hy,hv⟩ := ih
    have hp : Continuous (fun t => normSq (orbit dt u a t n).z) :=
      Complex.continuous_normSq.comp hz
    simp only [orbit,advance,carrierFrequencySq,radius,scale,drive,scaledLoad]
    and_intros <;> fun_prop

def Circular (dt : ℝ) (u : ℂ) :=
  normSq u = 1 ∧ u.im ≠ 0 ∧ (↑(2-dt^2*409 : ℝ) : ℂ) = u + starRingEnd ℂ u

theorem available (dt : ℝ) (ht : 0 < dt) (hs : dt^2*409 < 4) :
    ∃ u, Circular dt u := by
  let x := 1-dt^2*409/2
  have hx : 0 < 1-x^2 := by
    have h1 : 0 < 1-x := by unfold x; nlinarith
    have h2 : 0 < 1+x := by unfold x; linarith
    nlinarith [mul_pos h1 h2]
  refine ⟨⟨x,Real.sqrt (1-x^2)⟩,?_,(Real.sqrt_pos.2 hx).ne',?_⟩
  · change x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2) = 1
    rw [← sq,← sq,Real.sq_sqrt hx.le]
    ring
  · apply Complex.ext <;> simp [x,pow_two,Complex.mul_re,Complex.mul_im]
    ring

theorem zero (dt : ℝ) (u : ℂ) (a : ℝ) (hu : Circular dt u) (n : ℕ) :
    let q := orbit dt u a 0 n
    normSq q.z = a^2 ∧ q.old = u*q.z ∧ q.y = 1 ∧ q.v = 0 := by
  induction n with
  | zero => simp [orbit,Complex.normSq_ofReal,pow_two]
  | succ n ih =>
    obtain ⟨hp,ho,hy,hv⟩ := ih
    let q := orbit dt u a 0 n
    have hz : (advance dt 0 q).z = starRingEnd ℂ u * q.z := by
      change q.old = u*q.z at ho
      have he : carrierFrequencySq (radius (0^2) q.y) (0^10*normSq q.z) 24 = 409 := by
        norm_num [carrierFrequencySq,radius,chi0]
      simp only [advance,he,hu.2.2,ho]
      ring
    rw [orbit]
    change normSq (advance dt 0 q).z = _ ∧ (advance dt 0 q).old = _ ∧ _
    rw [hz,map_mul,Complex.normSq_conj,hu.1,one_mul,← mul_assoc u,Complex.mul_conj,hu.1]
    simp [q,advance,scale,hy,hv,hp]

end
end LeanDarkEnergy.ScaledCarrier
