import LeanDarkEnergy.LoadedLine

/-! A nonempty, spatially nonuniform preparation. Bounds are uniform in
the profile and position. This tests the local sign, not a distant source. -/
namespace LeanDarkEnergy.Station.CircularSector.Rising
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.EnergyTransfer
noncomputable section
set_option maxHeartbeats 2500000

def dt : ℝ := 1/64
def c : ℝ := 1-12*dt^2
def s := Real.sqrt (1-c^2)
def spin (i : ℤ) := Complex.I ^ i
structure Profile where
  r : ℤ → ℝ
  low : ∀ i, 10 ≤ r i
  high : ∀ i, r i ≤ 11

theorem unit (i : ℤ) : Complex.normSq (spin i) = 1 := by
  rw [spin,Complex.normSq_eq_norm_sq,norm_zpow,Complex.norm_I,one_zpow,one_pow]

theorem turn (i : ℤ) : spin (i+1) = Complex.I * spin i := by
  rw [spin,spin,zpow_add₀ Complex.I_ne_zero,zpow_one,mul_comm]

theorem mode (i : ℤ) : bond spin i = 12 * spin i := by
  have e := turn (i-1)
  rw [sub_add_cancel] at e
  have k : spin (i-1) = -Complex.I * spin i := by
    conv => rhs; rw [e]
    rw [← mul_assoc,neg_mul,Complex.I_mul_I]
    ring
  rw [bond,k,turn]
  ring

theorem sBand : 3/40 < s ∧ s < 1/12 ∧ c^2+s^2 = 1 := by
  have e : s^2 = 1-c^2 := Real.sq_sqrt (by norm_num [c,dt])
  have n : 0 ≤ s := Real.sqrt_nonneg _
  norm_num [c,dt] at e ⊢
  and_intros <;> nlinarith

theorem densityVec (r z : ℂ) :
    density (vec r z) = Complex.normSq r + 2*Complex.normSq z := by
  simp [density,vec,Fin.sum_univ_succ,map_mul]
  ring

namespace Profile
variable (f : Profile)
def rho (i : ℤ) := (f.r i)^2+2
def factor (i : ℤ) := Real.sqrt ((125 - f.rho i) / f.rho i)
def q : Amplitudes :=
  ⟨fun i => (f.factor i:ℂ)*f.r i,fun i => (f.factor i:ℂ)*spin i,
   fun i => (f.r i:ℂ),spin⟩
def o : Amplitudes :=
  ⟨f.q.a,fun i => (1-Complex.I*dt)*f.q.b i,f.q.r,fun i => ((c:ℂ)+Complex.I*s)*spin i⟩
def A (i : ℤ) := inPhase dt c 12 f.q i
def obs (i : ℤ) := reading dt f.o f.q i

theorem bounds (i : ℤ) : 102 ≤ f.rho i ∧ f.rho i ≤ 123 := by
  unfold rho
  constructor <;> nlinarith [f.low i,f.high i]

theorem size (i : ℤ) : density ((fields f.q).chi i) = f.rho i := by
  simp [fields,q,densityVec,unit,rho,Complex.normSq_ofReal,pow_two]

theorem mass (i : ℤ) : localS (fields f.q) i = 125 := by
  obtain ⟨l,u⟩ := f.bounds i
  have hr : 0 < f.rho i := by linarith
  have ef : f.factor i ^ 2 = (125-f.rho i)/f.rho i :=
    Real.sq_sqrt (div_nonneg (by linarith) hr.le)
  have k := (eq_div_iff hr.ne').mp ef
  rw [localS,f.size]
  have p : density ((fields f.q).psi i) = f.factor i^2 * f.rho i := by
    simp [fields,q,densityVec,unit,rho,Complex.normSq_ofReal,pow_two]
    ring
  rw [p,k]
  ring

theorem zeroDet (i : ℤ) : bond (det f.q) i = 0 := by
  have h (j) : det f.q j = 0 := by simp [det,q]; ring
  simp [bond,h]

theorem drive (i : ℤ) : -220 < loadTerm (fields f.q) i ∧ loadTerm (fields f.q) i < -100 := by
  obtain ⟨l,u⟩ := f.bounds i
  have a := (show Odd 5 by decide).strictMono_pow.monotone (sub_le_sub_right l (361:ℝ))
  have b := (show Odd 5 by decide).strictMono_pow.monotone (sub_le_sub_right u (361:ℝ))
  have r := f.mass i
  rw [localS,f.size] at r
  rw [loadTerm,radialCoefficient,f.size]
  norm_num [chi0] at a b ⊢
  constructor <;> linarith only [a,b,r,l,u]

theorem A_bound (i : ℤ) : 101/100 < f.A i ∧ f.A i < 106/100 := by
  obtain ⟨l,u⟩ := f.drive i
  unfold A inPhase c dt
  constructor <;> linarith

theorem prepared (i : ℤ) : Prepared dt c s dt 12 125 f.o f.q i := by
  have h := f.bounds i
  have hr : 0 < f.rho i := by linarith
  have p : 0 < f.factor i := Real.sqrt_pos.mpr (div_pos (by linarith) hr)
  have a : 0 < f.r i := by linarith [f.low i]
  have z : spin i ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero
  refine ⟨f.zeroDet i,?_,rfl,rfl,rfl,f.mass i,z,?_,lt_trans (by norm_num) (f.A_bound i).1⟩
  · simpa [q] using mode i
  · simp [q,p.ne',a.ne',z]

theorem localOrder {i j : ℤ} (r : f.r i < f.r j) :
    frequency (f.obs i) < frequency (f.obs j) := by
  have p : lack f.q j < lack f.q i := by
    rw [lack,lack,f.size,f.size,rho,rho]
    nlinarith [f.low i,f.low j]
  have a : 3/5 ≤ lack f.q j := by
    rw [lack,f.size]
    linarith [(f.bounds j).2]
  exact (frequencySwitch (f.prepared j) (f.prepared i) (by norm_num [dt])
    (by norm_num [dt]) (by linarith [sBand.1]) (by norm_num [dt])
    (by linarith) p).2 a

theorem newZ (i : ℤ) : (next dt f.o f.q).z i = ((f.A i:ℂ)-Complex.I*s)*spin i := by
  have p := f.prepared i
  change _ = ((f.A i:ℂ)-Complex.I*s)*f.q.z i
  simp only [next,advance,p.oldZ,p.area,p.wave,A,inPhase]
  push_cast
  ring

theorem newR (i : ℤ) :
    ∃ u : ℝ, f.r i < u ∧ (next dt f.o f.q).r i = (u:ℂ) := by
  let L := loadTerm (fields f.q) i
  let D := f.r (i+1) - 2*f.r i + f.r (i-1)
  have hd : -2 ≤ D := by
    unfold D
    linarith [f.low (i+1),f.low (i-1),f.high i]
  have h : L < -100 := (f.drive i).2
  have pos : 0 < -L * f.r i + 12*D := by nlinarith [f.low i]
  refine ⟨f.r i + dt^2 * (-L*f.r i + 12*D),lt_add_of_pos_right _ (mul_pos (by norm_num [dt]) pos),?_⟩
  simp only [next,advance,f.zeroDet,o,L,D]
  unfold bond
  change 2 * (f.r i:ℂ) - (f.r i:ℂ) + (dt:ℂ)^2 *
    (-(loadTerm (fields f.q) i:ℂ)*f.r i - 2*strength*0*star (f.q.b i) -
    2*(-6*((f.r (i+1):ℂ)-2*f.r i+f.r (i-1)))) = _
  push_cast
  ring

theorem grows (i : ℤ) :
    density ((fields f.q).chi i) <
    density ((push axial dt (fields f.o) (fields f.q)).chi i) := by
  obtain ⟨v,h,e⟩ := f.newR i
  rw [f.size,closed]
  change f.rho i < density (vec ((next dt f.o f.q).r i) ((next dt f.o f.q).z i))
  rw [densityVec,f.newZ i,e,map_mul,unit,mul_one]
  have nz : Complex.normSq ((f.A i:ℂ)-Complex.I*s) = (f.A i)^2 + s^2 := by
    simp [Complex.normSq_apply,pow_two]
  rw [nz,Complex.normSq_ofReal,rho]
  nlinarith [f.low i,(f.A_bound i).1,sq_nonneg s]

private theorem flux (w c s a b : ℝ) (z : ℂ) :
    chiBondCurrent w (vec 0 z) (vec 0 (Complex.I*z))
      (half (vec 0 (((c:ℂ)+Complex.I*s)*z)) (vec 0 (((a:ℂ)-Complex.I*s)*z)))
      (half (vec 0 (((c:ℂ)+Complex.I*s)*(Complex.I*z)))
        (vec 0 (((b:ℂ)-Complex.I*s)*(Complex.I*z)))) =
    w * Complex.normSq z * (4*s+a-b) := by
  simp [chiBondCurrent,realPair,c3Add,difference,half,vec,Fin.sum_univ_succ,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem forward (i : ℤ) : 0 < (f.obs i).energy := by
  have h (d : C19Neighbor) (e : c19Coord 0 d = 1) :
      0 < localPower axial (fields f.o) (fields f.q) (fields (next dt f.o f.q)) i d := by
    have readEq (u : Amplitudes) (j : ℤ) : read (fields u) j = vec 0 (u.z j) := by
      funext k
      fin_cases k <;> simp [read,fields,optical,vec]
    simp only [localPower,readEq,axial,e,f.newZ]
    change 0 < chiBondCurrent (c19Weight d) (vec 0 (spin i)) (vec 0 (spin (i+1)))
      (half (vec 0 (((c:ℂ)+Complex.I*s)*spin i)) _)
      (half (vec 0 (((c:ℂ)+Complex.I*s)*spin (i+1))) _)
    rw [turn,flux,unit,mul_one]
    apply mul_pos
    · unfold c19Weight
      split <;> norm_num
    linarith [sBand.1,(f.A_bound i).1,(f.A_bound (i+1)).2]
  rw [obs,reading,closed]
  simp only [sample]
  apply Finset.sum_pos'
  · intro d _
    split
    · exact (h _ ‹_›).le
    exact le_rfl
  refine ⟨0,Finset.mem_univ _,?_⟩
  rw [ite_eq_left (show c19Coord 0 0 = 1 by decide)]
  exact h 0 (by decide)

attribute [local irreducible] obs A q o s

theorem detector (i : ℤ) : valid (f.obs i) ∧
    (f.obs i).clock = Real.arctan (dt/(1-dt^2*125)) ∧
    (9/10)*s < (f.obs i).line ∧ (f.obs i).line < s := by
  have e := phases (f.prepared i) (by norm_num [dt])
  have l : (f.obs i).line = Real.arctan (s / f.A i) := by simpa only [obs,A] using e.1
  have k : (f.obs i).clock = Real.arctan (dt/(1-dt^2*125)) := by simpa only [obs] using e.2
  have sp : 0 < s := by linarith [sBand.1]
  obtain ⟨a,b⟩ := f.A_bound i
  have p : 0 < f.A i := by linarith
  have h := div_pos sp p
  unfold valid
  refine ⟨⟨?_,?_,f.forward i⟩,k,?_,?_⟩
  · rw [k,Real.arctan_pos]
    norm_num [dt]
  · rw [l]
    exact Real.arctan_pos.mpr h
  · have t : s/f.A i < 1/12 := (div_lt_iff₀ p).mpr (by linarith [sBand.2.1])
    have sq : Real.sqrt (1+(s/f.A i)^2) < 101/100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith
    have r := Real.sin_le (Real.arctan_pos.mpr h).le
    rw [Real.sin_arctan] at r
    rw [l]
    refine lt_of_lt_of_le ?_ r
    rw [lt_div_iff₀ (by positivity)]
    refine lt_trans (mul_lt_mul_of_pos_left sq (mul_pos (by norm_num) sp)) ?_
    rw [lt_div_iff₀ p]
    nlinarith [mul_lt_mul_of_pos_left b sp]
  · rw [l]
    exact (Real.arctan_le_self h.le).trans_lt ((div_lt_iff₀ p).mpr (by
      nlinarith [mul_lt_mul_of_pos_left a sp]))

open LeanDarkEnergy.Line.Enclose.Rules

theorem ordered {i j k : ℤ} (a : f.r k < f.r j) (b : f.r j < f.r i) :
    0 < redshift (f.obs i) (f.obs j) ∧
    redshift (f.obs i) (f.obs j) < redshift (f.obs i) (f.obs k) ∧
    deficit (f.obs i) (f.obs k) ≤ 0.1 := by
  obtain ⟨vi,ci,_,li⟩ := f.detector i
  obtain ⟨vj,_,_,_⟩ := f.detector j
  obtain ⟨vk,ck,lk,_⟩ := f.detector k
  have pi : 0 < frequency (f.obs i) := div_pos vi.2.1 vi.1
  have pj : 0 < frequency (f.obs j) := div_pos vj.2.1 vj.1
  have pk : 0 < frequency (f.obs k) := div_pos vk.2.1 vk.1
  refine ⟨sub_pos.mpr ((one_lt_div pj).mpr (f.localOrder b)),
    sub_lt_sub_right (div_lt_div_of_pos_left pi pk (f.localOrder a)) _,?_⟩
  rw [deficit,frequency,frequency,ck.trans ci.symm,
    div_div_div_cancel_right₀ vi.1.ne',sub_le_comm,le_div_iff₀ vi.2.1]
  linarith

end Profile
end
end LeanDarkEnergy.Station.CircularSector.Rising
