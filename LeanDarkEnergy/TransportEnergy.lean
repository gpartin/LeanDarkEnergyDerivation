import LeanDarkEnergy.TransportSplit

/-! P1.2. Instantaneous action power and directed storage. -/
namespace LeanDarkEnergy.TransportEnergy
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.PsiPhaseCurrent
open LeanDarkEnergy.EnergyTransfer LeanDarkEnergy.TransportSplit
noncomputable section

structure Endpoint where
  W : C3
  Wdot : C3
  chi : C3
  chiDot : C3

def power (w : ℝ) (a b : Endpoint) : ℝ :=
  areaBondCurrent w a.W b.W a.Wdot b.Wdot +
  chiBondCurrent w a.chi b.chi a.chiDot b.chiDot

theorem reverse_power (w : ℝ) (a b : Endpoint) : power w b a = -power w a b := by
  unfold power
  rw [area_bond_current_antisymmetric, chi_bond_current_antisymmetric]
  ring

variable {S : Type}
def flux (f : Bool) (g : C19Lattice S) (v : S → Endpoint) (e : C19Edge S) :=
  power (weight f e.2) (v e.1) (v (g.neighbor e.1 e.2))

theorem reverse_flux (f : Bool) (g : C19Lattice S) (v : S → Endpoint) (e : C19Edge S) :
    flux f g v (reverseEdge g e) = -flux f g v e := by
  rcases e with ⟨i,d⟩
  simp only [flux,reverseEdge,reverse_weight,g.neighbor_reverse]
  exact reverse_power _ _ _

theorem boundary_power [Fintype S] (f : Bool) (g : C19Lattice S) (v : S → Endpoint)
    (inside : S → Prop) [DecidablePred inside] :
    (∑ e : C19Edge S, if inside e.1 then flux f g v e else 0) =
    ∑ e : C19Edge S, if inside e.1 ∧ ¬inside (g.neighbor e.1 e.2)
      then flux f g v e else 0 := by
  exact finite_region_current_eq_outward_boundary (reverseEdgeEquiv g)
    (reverse_edge_involution g) (flux f g v) (reverse_flux f g v)
    (fun e => inside e.1)

def planePower (axis : Fin 3) (f : Bool) (g : C19Lattice S) (v : S → Endpoint) (i : S) :=
  ∑ d : C19Neighbor, if c19Coord axis d = 1 then flux f g v (i,d) else 0

theorem axial_power (axis : Fin 3) (f : Bool) (g : C19Lattice S) (v : S → Endpoint)
    (i : S) (b : Endpoint) (plane : ∀ d, c19Coord axis d = 1 → v (g.neighbor i d) = b) :
    planePower axis f g v i = (if f then 2 else 4) * power 1 (v i) b := by
  unfold planePower
  rw [← cut_weight axis f, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : c19Coord axis d = 1
  · simp only [ite_eq_left h, flux, plane d h, power, areaBondCurrent, chiBondCurrent]
    ring
  · simp [h]

theorem axial_ratio (axis : Fin 3) (g : C19Lattice S) (v : S → Endpoint)
    (i : S) (b : Endpoint) (plane : ∀ d, c19Coord axis d = 1 → v (g.neighbor i d) = b) :
    planePower axis false g v i = 2 * planePower axis true g v i := by
  rw [axial_power axis false g v i b plane, axial_power axis true g v i b plane]
  simp
  ring

def rotating (r : ℝ) (v : C3) : C3 := fun j => -Complex.I * (r:ℂ) * v j

theorem rotation_pair (r : ℝ) (a b : C3) :
    realPair (difference a b) (c3Add (rotating r a) (rotating r b)) =
    (-2*r) * imagPair a b := by
  unfold realPair imagPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [difference,c3Add,rotating,Complex.mul_re,Complex.mul_im]
  ring

def rotor (r : ℝ) (c a : C3) : Endpoint := ⟨a,rotating r a,c,0⟩

theorem rotor_power (w r : ℝ) (c e a b : C3) :
    power w (rotor r c a) (rotor r e b) = r * phaseInflow w a b := by
  simp only [power,rotor,areaBondCurrent,rotation_pair,phaseInflow,chiBondCurrent]
  have hz : realPair (difference c e) (c3Add 0 0) = 0 := by simp [realPair,c3Add]
  rw [hz]
  ring

theorem quarter_edge_power (d : C19Neighbor) (hd : 6 ≤ d.val) (r : ℝ) (c v : C3) :
    power (c19Weight d) (rotor r c v) (rotor r c (fun j => quarter d * v j)) = 0 := by
  rw [rotor_power,quarter_edge_zero d hd,mul_zero]

theorem quarter_face_power (axis : Fin 3) (d : C19Neighbor)
    (hd : d.val < 6) (ha : c19Coord axis d = 1) (r : ℝ) (hr : 0 < r)
    (c v : C3) (hv : 0 < density v) :
    0 < power (c19Weight d) (rotor r c v) (rotor r c (fun j => quarter d * v j)) := by
  rw [rotor_power]
  exact mul_pos hr (quarter_face_positive axis d hd ha v hv)

theorem scaled_difference (z : ℂ) (v : C3) :
    density (difference v (fun j => z * v j)) = Complex.normSq (z-1) * density v := by
  have h : difference v (fun j => z * v j) = fun j => (z-1) * v j := by
    funext j
    simp [difference]
    ring
  rw [h]
  unfold density
  rw [Finset.mul_sum]
  simp only [map_mul]

set_option maxHeartbeats 1600000 in
theorem group_factor (f : Bool) :
    (∑ d : C19Neighbor, weight f d * Complex.normSq (quarter d - 1)) = 24 := by
  cases f <;> norm_num [Fin.sum_univ_succ, weight, quarter, turn, c19Weight, c19Coord,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

/-- Each group carries one half of the directed spatial area energy. -/
theorem quarter_storage (f : Bool) (v : C3) :
    (∑ d : C19Neighbor, areaBondEnergy (weight f d) v (fun j => quarter d * v j)) =
      12 * density v / chi0^2 := by
  calc
    _ = (∑ d : C19Neighbor, weight f d * Complex.normSq (quarter d - 1)) *
        (density v / (2 * chi0^2)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [areaBondEnergy, scaled_difference]
      ring
    _ = _ := by rw [group_factor]; ring

/-- Each fixed offset enumerates the same sites once as the center moves. -/
def shift (g : C19Lattice S) (d : C19Neighbor) : S ≃ S where
  toFun i := g.neighbor i d
  invFun i := g.neighbor i (c19Reverse d)
  left_inv i := g.neighbor_reverse i d
  right_inv i := by
    have h : c19Reverse (c19Reverse d) = d := by fin_cases d <;> rfl
    simpa only [h] using g.neighbor_reverse i (c19Reverse d)

theorem recenter [Fintype S] (g : C19Lattice S) (d : C19Neighbor) (x : S → ℝ) :
    (∑ i, x (g.neighbor i d)) = ∑ i, x i :=
  (shift g d).sum_comp x

def tally [Fintype S] (g : C19Lattice S) (x : S → ℝ) (f : Bool) : ℝ :=
  ∑ i, ∑ d : C19Neighbor, if decide (d.val < 6) = f then x (g.neighbor i d) else 0

theorem tally_copies [Fintype S] (g : C19Lattice S) (x : S → ℝ) (f : Bool) :
    tally g x f = (if f then 6 else 12) * ∑ i, x i := by
  unfold tally
  rw [Finset.sum_comm]
  cases f <;> norm_num [Fin.sum_univ_succ, recenter]
  ring

/-- This holds for any site readout, even one supported on a single site.
Cross multiplication avoids a nonzero-total assumption. -/
theorem overlap_identity [Fintype S] (g : C19Lattice S) (x : S → ℝ) :
    19 * ((∑ i, x i) + tally g x false) =
      13 * ((∑ i, x i) + tally g x false + tally g x true) := by
  rw [tally_copies, tally_copies]
  simp
  ring

end
end LeanDarkEnergy.TransportEnergy
