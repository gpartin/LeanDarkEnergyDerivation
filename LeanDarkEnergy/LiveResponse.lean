import LeanDarkEnergy.ScaledCarrier

/-! Factor the physical t^10 out of the well, force and second difference
before taking a limit. Nothing in the update is renormalized. -/
namespace LeanDarkEnergy.LiveResponse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.SlowRelease
open LeanDarkEnergy.ScaledCarrier LeanDarkEnergy.FlatZoom
open LeanDarkEnergy.QuarterCell LeanDarkEnergy.PreparedSplit
open LeanDarkEnergy.CapacityBridge LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.IntervalCapacity LeanDarkEnergy.CollectiveResponse
open LeanDarkEnergy.BalancedCarrier
noncomputable section

def bare (t y : ℝ) := 3*19^2*(y-t^2*y^2/4)^5
def radial (t : ℝ) (q : Orbit) :=
  bare t q.y - (409/361)*Complex.normSq q.z
def r (t : ℝ) (q : Orbit) := radius (t^2) q.y
def A (t : ℝ) (q : Orbit) := r t q * radial t q
def packet (t : ℝ) (q : Orbit) := layers phase (t^2) (lift t q)

theorem scale_well (t y : ℝ) :
    3*(361-(radius (t^2) y)^2)^5/19^8 = t^10*bare t y := by
  have h : 361-(radius (t^2) y)^2 = 19^2*t^2*(y-t^2*y^2/4) := by
    unfold radius
    ring
  rw [h,bare,mul_pow,mul_pow]
  ring

theorem fields (t : ℝ) (q : Orbit) :
    well (packet t q).2 = count*t^10*(r t q)^2*bare t q.y ∧
    budget grid (packet t q).2 = count*t^10*(r t q)^2*radial t q := by
  have hx : (packet t q).2 = init (r t q) 0 (lift t q).z := identify _ _
  rw [hx]
  obtain ⟨hw,hb⟩ := carrier (r t q) (lift t q).z
  rw [hw,hb,norm_lift,radial,r,scale_well]
  constructor <;> ring

def speed (dt : ℝ) (u : ℂ) (a t : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => speed dt u a t n + A t (orbit dt u a t n)

theorem velocity (dt : ℝ) (u : ℂ) (a t : ℝ) (n : ℕ) :
    19*t^2*(orbit dt u a t n).v/2 = dt^2*t^10*speed dt u a t n := by
  induction n with
  | zero => simp [speed,orbit]
  | succ n ih =>
    rw [orbit,speed]
    simp only [ScaledCarrier.advance,mul_add,add_div,ih]
    unfold A r radial bare radius scale drive scaledLoad spatialFactor chi0
    ring

theorem sum_radius (x : ℝ) (z : ℂ) :
    total (state phase z x).chi = count * x^2 := by
  rw [identify]
  unfold total
  simp_rw [fun i => (densities x 0 z i).1]
  simp [count]

def path (dt : ℝ) (u : ℂ) (a t : ℝ) (n : ℕ) :=
  packet t (orbit dt u a t n)

def curve (t dt s : ℝ) (q : Orbit) :=
  (r t q)^2*radial t q + dt^2*t^10/2*((s+A t q)^2+s^2)

theorem curvature (dt : ℝ) (u : ℂ) (a t : ℝ) (n : ℕ) :
    inc (path dt u a t (n+1))-inc (path dt u a t n) =
    2*dt^2*count*t^10*curve t dt (speed dt u a t n) (orbit dt u a t n) := by
  let q := orbit dt u a t n
  let w := orbit dt u a t (n+1)
  have hv : w.y + w.v = q.y := sub_add_cancel _ _
  have old : radius (t^2) (q.y+q.v) = r t q - dt^2*t^10*speed dt u a t n := by
    rw [← velocity]
    unfold r radius q
    ring
  have nxt : radius (t^2) w.y =
      r t q + dt^2*t^10*(speed dt u a t n + A t q) := by
    rw [show speed dt u a t n + A t q = speed dt u a t (n+1) from rfl,← velocity]
    change _ = r t q + 19*t^2*w.v/2
    unfold r radius
    rw [← hv]
    ring
  change inc (packet t w) - inc (packet t q) = _
  simp only [inc,packet,layers,lift,sum_radius,hv,nxt,old]
  change _ = 2*dt^2*count*t^10*curve t dt (speed dt u a t n) q
  unfold curve A r
  ring

end
end LeanDarkEnergy.LiveResponse
