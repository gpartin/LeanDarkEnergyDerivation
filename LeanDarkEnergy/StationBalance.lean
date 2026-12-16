import LeanDarkEnergy.StationPort

namespace LeanDarkEnergy.Station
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
open LeanDarkEnergy.Slab
open scoped Classical
open Complex (normSq)

variable {S : Type}
def read (q : State S) (i : S) := optical (q.chi i)

def loadForce (g : C19Lattice S) (q : State S) (i : S) :=
  optical (fun j =>
    -((density (q.psi i) + radialCoefficient q i:ℝ):ℂ) * q.chi i j -
      ((2 / chi0 ^ 2 : ℝ) : ℂ) *
      standardCross (c3Conj (q.psi i)) (areaResponse g q i) j)

theorem on_channel (g : C19Lattice S) (o q : State S) (i : S) (dt : ℝ) (j : Fin 3) :
    read (push g dt o q) i j - 2 * read q i j + read o i j =
    (dt:ℂ)^2 * (loadForce g q i j +
      ∑ d, (2:ℂ) * c19Weight d * difference (read q i) (read q (g.neighbor i d)) j) := by
  by_cases h : j = 0
  · simp [read,optical,h,loadForce,difference]
  have eq : (∑ d, (2:ℂ) * c19Weight d * (q.chi (g.neighbor i d) j - q.chi i j)) =
      -(2:ℂ) * chiSpringResponse g q i j := by
    unfold chiSpringResponse c19Response
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp only [read,push,stepVector,chiAcceleration,optical,h,ite_false,difference,loadForce,eq]
  ring

theorem channel_kinetic (g : C19Lattice S) (o q : State S) (i : S) (dt : ℝ) :
    let c := read (push g dt o q) i
    let v := half (read o i) c
    kinetic (read q i) c - kinetic (read o i) (read q i) =
    dt^2 * (realPair (loadForce g q i) v +
       ∑ d, 2*c19Weight d * realPair (difference (read q i) (read q (g.neighbor i d))) v) := by
  dsimp only
  rw [link_kinetic]
  simp only [realPair,on_channel,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset C19Neighbor))]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have re (t : ℝ) (z : ℂ) : ((t:ℂ)*z).re = t*z.re := by simp [Complex.mul_re]
  have dbl (z : ℂ) : (2*z).re = 2*z.re := by simp [Complex.mul_re]
  simp only [map_mul,Complex.conj_ofReal,map_add,map_sum,map_ofNat,
    mul_assoc,← Complex.ofReal_pow,re,dbl,add_mul,Complex.add_re,
    Finset.sum_mul,Complex.re_sum]

def channelEnergy (g : C19Lattice S) (o q : State S) (i : S) (dt : ℝ) :=
  kinetic (read o i) (read q i) + dt^2 *
    ∑ d, storedLink (c19Weight d) (read o i) (read o (g.neighbor i d))
        (read q i) (read q (g.neighbor i d))

def localPower (g : C19Lattice S) (o q n : State S) (i : S) (d : C19Neighbor) :=
  let v := fun k => half (read o k) (read n k)
  chiBondCurrent (c19Weight d) (read q i) (read q (g.neighbor i d)) (v i) (v (g.neighbor i d))

theorem action_balance (g : C19Lattice S) (o q : State S) (i : S) (dt : ℝ) :
    let n := push g dt o q
    channelEnergy g q n i dt - channelEnergy g o q i dt =
      dt^2 * (realPair (loadForce g q i) (half (read o i) (read n i)) -
        ∑ d, localPower g o q n i d) := by
  have h := channel_kinetic g o q i dt
  let n := push g dt o q
  have k := Finset.sum_congr (s₁:=Finset.univ) rfl (fun d _ =>
    link_work (c19Weight d) (read o i) (read o (g.neighbor i d))
      (read q i) (read q (g.neighbor i d)) (read n i) (read n (g.neighbor i d)))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib] at k
  dsimp only [channelEnergy,localPower,n] at *
  linear_combination h + dt^2 * k

end
end LeanDarkEnergy.Station
