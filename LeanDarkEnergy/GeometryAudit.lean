import LeanDarkEnergy.V37Substrate

/-!
# C19 geometry audit

These are exact geometric facts.  They do not identify any orbit with matter
or dark energy.
-/

namespace LeanDarkEnergy.GeometryAudit

open LeanDarkEnergy.V37Substrate

def faceCount : ℕ := 6

def edgeCount : ℕ := 12

def centerCount : ℕ := 1

theorem c19_position_count : centerCount + faceCount + edgeCount = 19 := by
  norm_num [centerCount, faceCount, edgeCount]

theorem nonface_position_count : centerCount + edgeCount = 13 := by
  norm_num [centerCount, edgeCount]

theorem face_total_relative_weight : faceCount * 2 = 12 := by
  norm_num [faceCount]

theorem edge_total_relative_weight : edgeCount * 1 = 12 := by
  norm_num [edgeCount]

theorem face_edge_weight_balance : faceCount * 2 = edgeCount * 1 := by
  norm_num [faceCount, edgeCount]

theorem c19_reverse_involution (neighbor : C19Neighbor) :
    c19Reverse (c19Reverse neighbor) = neighbor := by
  fin_cases neighbor <;> rfl

theorem c19_reverse_weight (neighbor : C19Neighbor) :
    c19Weight (c19Reverse neighbor) = c19Weight neighbor := by
  fin_cases neighbor <;> rfl

theorem face_neighbor_weight (neighbor : C19Neighbor)
    (h : neighbor.val < 6) : c19Weight neighbor = 2 := by
  simp [c19Weight, h]

theorem edge_neighbor_weight (neighbor : C19Neighbor)
    (h : 6 ≤ neighbor.val) : c19Weight neighbor = 1 := by
  simp [c19Weight, Nat.not_lt.mpr h]

end LeanDarkEnergy.GeometryAudit

