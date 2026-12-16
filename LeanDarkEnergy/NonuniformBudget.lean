import LeanDarkEnergy.SlowRelease

/-! Finite closed C19 lattice. No uniformity or phase assumptions. -/
namespace LeanDarkEnergy.NonuniformBudget
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.GeometryAudit
open LeanDarkEnergy.EnergyTransfer LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.PopulationBound
noncomputable section
variable {S : Type}

theorem triple (c p G : C3) :
    realPair c (standardCross (c3Conj p) G) = realPair (standardCross c p) G := by
  simp [realPair,Fin.sum_univ_succ,standardCross,c3Conj,Complex.mul_re,Complex.mul_im]
  ring

theorem on_site (c p G H : C3) (a b : ℝ) :
    realPair c (fun j => -(a:ℂ)*c j - (b:ℂ)*standardCross (c3Conj p) G j - 2*H j) =
      -a*density c - b*realPair (standardCross c p) G - 2*realPair c H := by
  rw [← triple]
  unfold realPair density
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

def grad (u v : C3) := realPair u (difference v u)

theorem polarization (u v : C3) :
    2*grad u v - density (difference u v) = density u - density v := by
  unfold grad realPair density
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [difference,Complex.normSq_apply,Complex.mul_re]
  ring

theorem gather (g : C19Lattice S) (x : S → C3) (i : S) :
    realPair (x i) (c19Response g x i) =
    ∑ d, c19Weight d * grad (x i) (x (g.neighbor i d)) := by
  unfold realPair c19Response grad
  simp only [realPair,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  simp [difference,Complex.mul_re,Complex.mul_im]
  ring

variable [Fintype S]

def cost (g : C19Lattice S) (x : S → C3) :=
  ∑ i, ∑ d, c19Weight d * density (difference (x i) (x (g.neighbor i d)))

theorem closed_gradient (g : C19Lattice S) (x : S → C3) :
    2*(∑ i, realPair (x i) (c19Response g x i)) = cost g x := by
  let J : C19Edge S → ℝ := fun e => c19Weight e.2 *
    (density (x e.1) - density (x (g.neighbor e.1 e.2)))
  have h := closed_lattice_total_current_zero g J (by
    rintro ⟨i,d⟩
    simp [J,reverseEdge,c19_reverse_weight,g.neighbor_reverse]
    ring)
  rw [Fintype.sum_prod_type] at h
  rw [← sub_eq_zero, ← h]
  unfold cost
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [gather, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  dsimp [J]
  rw [← polarization]
  ring

def well (q : State S) :=
  ∑ i, -radialCoefficient q i * density (q.chi i)

def load (q : State S) :=
  ∑ i, density (q.psi i) * density (q.chi i)

def budget (g : C19Lattice S) (q : State S) :=
  well q - load q - cost g (crossAreaField q)/chi0^2 - cost g q.chi

theorem work (g : C19Lattice S) (q : State S) :
    (∑ i, realPair (q.chi i) (chiAcceleration g q i)) = budget g q := by
  have localEq (i : S) :
      realPair (q.chi i) (chiAcceleration g q i) =
      -radialCoefficient q i * density (q.chi i) -
        density (q.psi i) * density (q.chi i) -
        (2/chi0^2)*realPair (crossAreaField q i) (c19Response g (crossAreaField q) i) -
        2*realPair (q.chi i) (c19Response g q.chi i) := by
    unfold chiAcceleration
    rw [on_site]
    unfold areaResponse chiSpringResponse crossAreaField
    ring
  simp_rw [localEq]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold budget well load
  rw [← closed_gradient, ← closed_gradient]
  ring

def stepChi (g : C19Lattice S) (q : State S) (old : S → C3) (dt : ℝ) (i : S) :=
  stepVector (old i) (q.chi i) (chiAcceleration g q i) dt

def total (x : S → C3) := ∑ i, density (x i)
def move (x y : S → C3) := ∑ i, density (difference (x i) (y i))

theorem second_change (g : C19Lattice S) (q : State S) (old : S → C3) (dt : ℝ) :
    let nxt := stepChi g q old dt
    total nxt - 2*total q.chi + total old =
      move q.chi nxt + move q.chi old + 2*dt^2*budget g q := by
  dsimp only
  rw [← work]
  unfold total move
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact centered_density _ _ _ _

theorem next_increases (g : C19Lattice S) (q : State S) (old : S → C3) (dt : ℝ) :
    let nxt := stepChi g q old dt
    total q.chi < total nxt ↔
      0 < total q.chi - total old + move q.chi nxt + move q.chi old + 2*dt^2*budget g q := by
  have h := second_change g q old dt
  dsimp only at h ⊢
  constructor <;> intro hn <;> linarith

theorem reserve_suffices (g : C19Lattice S) (q : State S) (old : S → C3) (dt : ℝ)
    (ht : 0 < dt) (hin : total old ≤ total q.chi)
    (hw : load q + cost g (crossAreaField q)/chi0^2 + cost g q.chi < well q) :
    total q.chi < total (stepChi g q old dt) := by
  apply (next_increases g q old dt).mpr
  have h : 0 < budget g q := by unfold budget; linarith
  have m (x y : S → C3) : 0 ≤ move x y :=
    Finset.sum_nonneg fun _ _ => positive_density _
  have h1 := m q.chi old
  have h2 := m q.chi (stepChi g q old dt)
  have hp : 0 < 2*dt^2*budget g q := by positivity
  linarith

/-- For fixed initial shape, define m as its dimensionless load
and u as the area cost divided by the local load. -/
theorem threshold (g : C19Lattice S) (q : State S) (d m u K : ℝ)
    (hk : 0 < K) (hu : 0 ≤ u)
    (h1 : well q = K * (1-d/4)^5)
    (h2 : load q = K * m / (1+48/361))
    (h3 : cost g (crossAreaField q)/chi0^2 = u*load q)
    (h4 : cost g q.chi = 0) :
    0 < budget g q ↔ m < (1+48/361)*(1-d/4)^5/(1+u) := by
  unfold budget
  rw [h3,h1,h2,h4,lt_div_iff₀ (by linarith : 0 < 1+u)]
  rw [show K * (1-d/4)^5 - K*m/(1+48/361) - u*(K*m/(1+48/361)) - 0 =
      K/(1+48/361) * ((1+48/361)*(1-d/4)^5-m*(1+u)) by ring]
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < K/(1+48/361))).trans sub_pos

end
end LeanDarkEnergy.NonuniformBudget