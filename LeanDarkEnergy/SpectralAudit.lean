import LeanDarkEnergy.GeometryAudit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# C19 Fourier-symbol audit

The face and edge expressions are the two cubic-orbit contributions to the
positive C19 neighbor-difference symbol.  The axial theorem is an important
negative result: a wave varying along one axis excites both bond orbits, so a
wave-vector sign class is not the same object as a face-only bond sector.
-/

namespace LeanDarkEnergy.SpectralAudit

noncomputable section

def faceSymbol (kx ky kz : ℝ) : ℝ :=
  4 * ((1 - Real.cos kx) + (1 - Real.cos ky) + (1 - Real.cos kz))

def edgeSymbol (kx ky kz : ℝ) : ℝ :=
  4 * ((1 - Real.cos kx * Real.cos ky) +
    (1 - Real.cos kx * Real.cos kz) +
    (1 - Real.cos ky * Real.cos kz))

def c19Symbol (kx ky kz : ℝ) : ℝ :=
  faceSymbol kx ky kz + edgeSymbol kx ky kz

theorem face_symbol_origin : faceSymbol 0 0 0 = 0 := by
  simp [faceSymbol]

theorem edge_symbol_origin : edgeSymbol 0 0 0 = 0 := by
  simp [edgeSymbol]

theorem c19_symbol_origin : c19Symbol 0 0 0 = 0 := by
  simp [c19Symbol, face_symbol_origin, edge_symbol_origin]

theorem face_symbol_axial (k : ℝ) :
    faceSymbol k 0 0 = 4 * (1 - Real.cos k) := by
  simp [faceSymbol]

theorem edge_symbol_axial (k : ℝ) :
    edgeSymbol k 0 0 = 8 * (1 - Real.cos k) := by
  simp [edgeSymbol]
  ring

theorem c19_symbol_axial (k : ℝ) :
    c19Symbol k 0 0 = 12 * (1 - Real.cos k) := by
  rw [c19Symbol, face_symbol_axial, edge_symbol_axial]
  ring

theorem c19_symbol_axial_pi : c19Symbol Real.pi 0 0 = 24 := by
  rw [c19_symbol_axial, Real.cos_pi]
  norm_num

end


end LeanDarkEnergy.SpectralAudit

