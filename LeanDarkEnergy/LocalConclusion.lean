import LeanDarkEnergy.LocalWitness

/-! Scope of the exact local solution. All fields are released with
both accelerations. No transport time is extracted from the station index. -/
namespace LeanDarkEnergy.Station.CircularSector.Rising
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line
open LeanDarkEnergy.BlochCarrierReduction
noncomputable section
set_option maxHeartbeats 1500000

theorem referenceDispersion :
    c = Real.cos (angle dt (24 * (1-Real.cos (Real.pi/2)))) ∧ c^2+s^2 = 1 := by
  have h : dt*Real.sqrt (24*(1-Real.cos (Real.pi/2)))/2 ≤ 1 := by
    rw [Real.cos_pi_div_two,sub_zero,mul_one]
    have e : Real.sqrt 24 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    unfold dt
    linarith
  rw [line_dispersion dt _ (by norm_num [dt]) h,Real.cos_pi_div_two]
  exact ⟨by simp [c],sBand.2.2⟩

theorem noNeighborPhase (i : ℤ) : spin (i+1) + spin (i-1) = 0 := by
  rw [turn]
  have b := turn (i-1)
  rw [sub_add_cancel] at b
  rw [b,← mul_assoc,Complex.I_mul_I]
  ring

theorem localShift (f : Profile) (i : ℤ) :
    0 < earlier ∧ earlier < (f.obs i).clock ∧
    (f.obs i).line < Real.arctan (s/c) ∧ frequency (f.obs i) < startColor := by
  have h : 0 < earlier := Real.arctan_pos.mpr (by norm_num [dt])
  have clk : earlier < (f.obs i).clock := by
    rw [(commonSource f i).2.2,earlier,recent]
    exact Real.arctan_strictMono (by norm_num [dt])
  have cpos : 0 < c := by norm_num [c,dt]
  have sp : 0 < s := by linarith [sBand.1]
  have optical : (f.obs i).line < Real.arctan (s/c) := by
    rw [Profile.obs,(phases (f.prepared i) (by norm_num [dt])).1]
    apply Real.arctan_strictMono
    exact div_lt_div_of_pos_left sp cpos
      (lt_trans (by norm_num [c,dt]) (f.A_bound i).1)
  refine ⟨h,clk,optical,?_⟩
  exact lt_trans (div_lt_div_of_pos_right optical (f.detector i).1.1)
    (div_lt_div_of_pos_left (Real.arctan_pos.mpr (div_pos sp cpos)) h clk)

/-- The two angular factors in the launch have unit spatial phase
and a common optical time phase. The first optical response contains
the complete well and Psi load. The neighboring phase terms cancel. -/
theorem localResponse (f : Profile) (i : ℤ) :
    (next dt f.o f.q).z i =
    ((c:ℂ) - Complex.I*s - (dt:ℂ)^2*(loadTerm (fields f.q) i:ℂ))*spin i := by
  rw [f.newZ,Profile.A,inPhase,c]
  push_cast
  ring

theorem equalLocalRadius (f g : Profile) (i j : ℤ) (h : f.r i = g.r j) :
    frequency (f.obs i) = frequency (g.obs j) := by rw [toneAt,toneAt,h]

/-- The measured frequency ordering has a specific cause on this pair.
The change of the well exceeds the opposite change of the Psi load. -/
theorem wellDominates (f : Profile) {i j : ℤ} (h : f.r i < f.r j) :
    let q := fields f.q
    0 < density (q.psi i) - density (q.psi j) ∧
    density (q.psi i) - density (q.psi j) < radialCoefficient q j - radialCoefficient q i := by
  have d : density ((fields f.q).chi i) < density ((fields f.q).chi j) := by
    rw [f.size,f.size,Profile.rho,Profile.rho]
    nlinarith [f.low i]
  have k : lack f.q j < lack f.q i := by unfold lack; linarith only [d]
  have l : 3/5 ≤ lack f.q j := by
    rw [lack,f.size]
    linarith [(f.bounds j).2]
  have z := (slopeSwitch (by linarith : 0 ≤ lack f.q j) k).2 l
  have p : loadTerm (fields f.q) i < loadTerm (fields f.q) j := by
    rw [loadIdentity,loadIdentity,f.mass,f.mass]
    linarith only [z]
  have x := f.mass i
  have y := f.mass j
  unfold localS at x y
  unfold loadTerm at p
  dsimp only
  constructor <;> linarith only [p,x,y,d]

/-- Existence of a free continuation is pure recursion on the
unmodified update. No history is computed by the proof. -/
theorem release (f : Profile) :
    ∃ x : WaveHistory, Clump.Free axial dt x ∧ x 0 = (fields f.o,fields f.q) ∧
      ∀ i, record axial i x 0 = f.obs i := by
  let step : State ℤ × State ℤ → State ℤ × State ℤ :=
    fun p => (p.2,push axial dt p.1 p.2)
  let x : WaveHistory := fun n => step^[n] (fields f.o,fields f.q)
  have free : Clump.Free axial dt x := by
    intro n
    unfold x
    rw [Function.iterate_succ_apply']
  refine ⟨x,free,rfl,?_⟩
  intro i
  rw [free_record axial i dt x free]
  rfl

/-- A *local* existence result. It does not say that the two adjacent
clock increments are the ages of photons from two different sources. -/
theorem localConclusion :
    ∃ (f : Profile) (x : WaveHistory), Clump.Free axial dt x ∧
      x 0 = (fields f.o,fields f.q) ∧ localFit f (6/19) ∧ (1:ℝ)-6/19 = 13/19 ∧
      ∀ i, record axial i x 0 = f.obs i ∧ valid (f.obs i) ∧
        density ((x 0).2.chi i) < density ((x 1).2.chi i) ∧
        frequency (f.obs i) < startColor := by
  obtain ⟨f,fit⟩ := localSix
  obtain ⟨x,live,start,m⟩ := release f
  refine ⟨f,x,live,start,fit,by norm_num,?_⟩
  intro i
  refine ⟨m i,(f.detector i).1,?_,(localShift f i).2.2.2⟩
  rw [live 0,start]
  exact f.grows i

end
end LeanDarkEnergy.Station.CircularSector.Rising
