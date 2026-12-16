import LeanDarkEnergy.TransportEnergy

namespace LeanDarkEnergy.QuarterCell
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.TransportSplit
noncomputable section

abbrev Site := PeriodicCubicSite 4
def grid := periodicC19Geometry 4

def root (k : ZMod 4) : ℂ := ![1,Complex.I,-1,-Complex.I] (k : Fin 4)
def phase (x : Site) := root (x 0) * root (x 1) * root (x 2)
def parity (x : Site) := (phase x)^2

theorem root_norm (k : ZMod 4) : Complex.normSq (root k) = 1 := by
  change Fin 4 at k
  fin_cases k <;> norm_num [root]

theorem forward (k : ZMod 4) : root (k+1) = Complex.I*root k := by
  have h : ∀ j : Fin 4, root (@Add.add (ZMod 4) _ j 1) = Complex.I*root j := by
    intro j
    fin_cases j
    · change Complex.I = Complex.I * 1
      ring
    · change -1 = Complex.I*Complex.I
      simp
    · change -Complex.I = Complex.I*(-1)
      ring
    · change 1 = Complex.I*(-Complex.I)
      simp
  exact h k

theorem backward (k : ZMod 4) : root (k+ -1) = -Complex.I*root k := by
  have h := forward (k+ -1)
  rw [show k + -1 + 1 = k by ring] at h
  conv => rhs; rw [h]
  rw [← mul_assoc]
  simp

theorem unit (x : Site) : Complex.normSq (phase x) = 1 := by
  simp [phase,map_mul,root_norm]

theorem hopping (x : Site) (d : C19Neighbor) :
    phase (grid.neighbor x d) = quarter d * phase x := by
  fin_cases d <;> norm_num [phase,grid,periodicC19Geometry,periodicC19Neighbor,
    quarter,turn,c19Coord,forward,backward] <;> ring_nf <;> simp [Complex.I_sq]

theorem sign (x : Site) (d : C19Neighbor) :
    parity (grid.neighbor x d) = if d.val < 6 then -parity x else parity x := by
  unfold parity
  rw [hopping,mul_pow]
  fin_cases d <;> norm_num [quarter,turn,c19Coord,Complex.I_sq]

theorem parity_norm (x : Site) : Complex.normSq (parity x) = 1 := by
  simp [parity,map_pow,unit]

end
end LeanDarkEnergy.QuarterCell
