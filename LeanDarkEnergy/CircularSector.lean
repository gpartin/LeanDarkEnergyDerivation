import LeanDarkEnergy.FieldInference

/-! Exact loaded circular sector. The amplitudes may vary with position.
The ordinary helix, beat, both bond orientations and all loads remain live. -/
namespace LeanDarkEnergy.Station.CircularSector
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.PopulationBound LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line
noncomputable section
set_option maxHeartbeats 2000000

def vec (a z : ℂ) : C3 := ![a,z,-Complex.I*z]
structure Amplitudes where
  a : ℤ → ℂ
  b : ℤ → ℂ
  r : ℤ → ℂ
  z : ℤ → ℂ

def fields (q : Amplitudes) : State ℤ :=
  ⟨fun i => vec (q.a i) (q.b i),fun i => vec (q.r i) (q.z i)⟩
def det (q : Amplitudes) (i : ℤ) := q.r i*q.b i - q.z i*q.a i
def bond (f : ℤ → ℂ) (i : ℤ) := -6 * (f (i+1)-2*f i+f (i-1))
def strength : ℂ := ((2 / chi0^2 : ℝ) : ℂ)

theorem readout (a z : ℂ) :
    helix (vec a z) = z ∧ beat (vec a z) = z * star a := by
  refine ⟨?_,rfl⟩
  apply Complex.ext <;> simp [helix,vec,Complex.mul_re,Complex.mul_im]

theorem response (q : Amplitudes) (i : ℤ) :
    areaResponse axial (fields q) i =
      ![0,Complex.I*bond (det q) i,bond (det q) i] := by
  let w : State ℤ := ⟨fun _ => 0, crossAreaField (fields q)⟩
  funext j
  change chiSpringResponse axial w i j = _
  rw [axialStencil]
  fin_cases j <;> simp [w,crossAreaField,standardCross,fields,vec,det,bond] <;> ring

def advance (dt : ℝ) (u v acc : ℂ) := 2*v-u+(dt:ℂ)^2 * acc
def next (dt : ℝ) (o q : Amplitudes) : Amplitudes where
  a i := advance dt (o.a i) (q.a i)
    (-(localS (fields q) i : ℂ)*q.a i + 2*strength*bond (det q) i*star (q.z i))
  b i := advance dt (o.b i) (q.b i)
    (-(localS (fields q) i : ℂ)*q.b i - strength*bond (det q) i*star (q.r i))
  r i := advance dt (o.r i) (q.r i)
    (-(loadTerm (fields q) i : ℂ)*q.r i - 2*strength*bond (det q) i*star (q.b i) -
      2*bond q.r i)
  z i := advance dt (o.z i) (q.z i)
    (-(loadTerm (fields q) i : ℂ)*q.z i + strength*bond (det q) i*star (q.a i) -
      2*bond q.z i)

theorem closed (dt : ℝ) (o q : Amplitudes) :
    push axial dt (fields o) (fields q) = fields (next dt o q) := by
  have extState {x y : State ℤ} (hp : x.psi = y.psi) (hc : x.chi = y.chi) : x = y := by
    cases x; cases y; simp_all only
  apply extState
  · funext i j
    simp only [push,stepVector,psiAcceleration,response]
    fin_cases j <;>
      simp [standardCross,c3Conj,fields,vec,next,advance,strength] <;>
      ring_nf <;> simp [Complex.I_sq]
    ring_nf
    simp
  · funext i j
    simp only [push,stepVector,chiAcceleration,response,axialStencil]
    fin_cases j <;>
      simp [standardCross,c3Conj,fields,vec,next,advance,strength,loadTerm,bond] <;>
      ring_nf <;> simp [Complex.I_sq]
    ring_nf
    simp

def twisted (d : ℤ) (p : ℂ) (q : Amplitudes) :=
  ∀ i, q.a (i+d) = q.a i ∧ q.b (i+d) = p*q.b i ∧
    q.r (i+d) = q.r i ∧ q.z (i+d) = p*q.z i

private theorem bondTwist {d : ℤ} {p : ℂ} {v : ℤ → ℂ}
    (h : ∀ i, v (i+d) = p*v i) (i : ℤ) : bond v (i+d) = p*bond v i := by
  unfold bond
  rw [show i+d+1=i+1+d by omega,show i+d-1=i-1+d by omega,h,h,h]
  ring

private theorem densityTwist (a z p : ℂ) (u : Complex.normSq p = 1) :
    density (vec a (p*z)) = density (vec a z) := by
  simp [density,Fin.sum_univ_succ,vec,map_mul,u]

theorem nextTwist {d : ℤ} {p : ℂ} (unit : Complex.normSq p = 1)
    {o q : Amplitudes} (ho : twisted d p o) (hq : twisted d p q) (dt : ℝ) :
    twisted d p (next dt o q) := by
  intro i
  obtain ⟨A,B,R,Z⟩ := ho i
  obtain ⟨a,b,r,z⟩ := hq i
  have dg (j : ℤ) : det q (j+d) = p*det q j := by
    obtain ⟨w,x,y,v⟩ := hq j
    rw [det,det,w,x,y,v]
    ring
  have br : bond q.r (i+d) = bond q.r i := by
    simpa using bondTwist (d:=d) (p:=1) (v:=q.r)
      (fun j => by rw [(hq j).2.2.1,one_mul]) i
  have bz := bondTwist (d:=d) (p:=p) (v:=q.z) (fun j => (hq j).2.2.2) i
  have bg := bondTwist dg i
  have ps : density ((fields q).psi (i+d)) = density ((fields q).psi i) := by
    simp only [fields,a,b,densityTwist _ _ _ unit]
  have ch : density ((fields q).chi (i+d)) = density ((fields q).chi i) := by
    simp only [fields,r,z,densityTwist _ _ _ unit]
  have cancel (w v : ℂ) : p*w * star (p*v) = w * star v := by
    have pp : star p * p = 1 := by
      rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,unit,Complex.ofReal_one]
    rw [star_mul]
    linear_combination (w*star v)*pp
  simp only [next,advance,A,B,R,Z,a,b,r,z,bg,br,bz,loadTerm,localS,radialCoefficient,
    ps,ch, mul_assoc (2*strength),cancel]
  and_intros <;> first | trivial | ring

/-- Any stationary spatial twist of the two initial layers persists,
including in an occupied medium with changing radial amplitudes. -/
theorem preserved (x : WaveHistory) (dt : ℝ) (live : Clump.Free axial dt x)
    {d : ℤ} {p : ℂ} (unit : Complex.normSq p = 1)
    {o q : Amplitudes} (ho : twisted d p o) (hq : twisted d p q)
    (initial : x 0 = (fields o,fields q)) (n : ℕ) :
    ∃ v : Amplitudes, (x n).2 = fields v ∧ twisted d p v := by
  have h (t : ℕ) : ∃ u v, x t = (fields u,fields v) ∧ twisted d p u ∧ twisted d p v := by
    induction t with
    | zero => exact ⟨o,q,initial,ho,hq⟩
    | succ t ih =>
      obtain ⟨u,v,e,m,l⟩ := ih
      refine ⟨v,next dt u v,?_,l,nextTwist unit m l dt⟩
      rw [live t,e]
      simp only [closed]
  obtain ⟨u,v,e,_,l⟩ := h n
  exact ⟨v,by rw [e],l⟩

theorem equalFrequency (x : WaveHistory) (dt : ℝ) (live : Clump.Free axial dt x)
    {d : ℤ} {p : ℂ} (unit : Complex.normSq p = 1)
    {o q : Amplitudes} (ho : twisted d p o) (hq : twisted d p q)
    (initial : x 0 = (fields o,fields q)) (n : ℕ) (i : ℤ) :
    frequency (record axial (i+d) x n) = frequency (record axial i x n) := by
  obtain ⟨v,hv,tv⟩ := preserved x dt live unit ho hq initial n
  obtain ⟨w,hw,tw⟩ := preserved x dt live unit ho hq initial (n+1)
  have eq (u v : ℂ) : delta (p*u) (p*v) = delta u v := by
    have pp : star p * p = 1 := by
      rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,unit,Complex.ofReal_one]
    unfold delta
    congr 1
    rw [star_mul]
    linear_combination (star u*v)*pp
  obtain ⟨a,b,_,z⟩ := tv i
  obtain ⟨A,B,_,Z⟩ := tw i
  simp only [frequency,record,sample,hv,hw,fields,(readout _ _).1,(readout _ _).2,
    a,b,z,A,B,Z,mul_assoc,eq]

end
end LeanDarkEnergy.Station.CircularSector
