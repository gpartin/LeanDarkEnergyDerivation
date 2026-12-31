import LeanDarkEnergy.PulseLaunch

namespace LeanDarkEnergy.Station.CircularSector.Pulse
open LeanDarkEnergy.V37Substrate LeanDarkEnergy.BlochCarrierReduction
open LeanDarkEnergy.SpatialRelease LeanDarkEnergy.Line LeanDarkEnergy.Line.Enclose.Rules
open Set
noncomputable section
set_option maxHeartbeats 2000000

open LeanDarkEnergy.EnergyTransfer
def value (P : Block) (i : ℤ) :=
  sample axial i (fields P.1) (fields P.2) (fields (step P).2)
def lineTag (P : Block) (i : ℤ) := helix ((fields P.2).chi i)
def beatTag (P : Block) (i : ℤ) := beat ((fields P.2).psi i)

theorem valueEq (P : Block) (i : ℤ) (n : ℕ) :
    record axial i (history P) n = value (run P n) i := by
  rw [record,history,history,succ]; rfl

theorem marks (P : Block) (i : ℤ) :
    lineTag P i = P.2.z i ∧ beatTag P i = P.2.b i * star (P.2.a i) :=
  ⟨(readout _ _).1,(readout _ _).2⟩

theorem constants {p : ℝ} (_hp : p ∈ domain) : 0 < A p ∧ 0 < B p ∧ 0 < clk p := by
  have b : 0 < B p := by unfold B; nlinarith [sq_nonneg p]
  exact ⟨by unfold A; linarith,b,Real.arctan_pos.mpr (by positivity)⟩

structure Measured (P : Block) (i : ℤ) (T : ℂ) (p v : ℝ) : Prop where
  tag : lineTag P i = Z T
  beat : beatTag P i = (p:ℂ)^2
  second : lineTag (step P) i = tailZ T v
  clock : (value P i).clock = clk p
  light : (value P i).line = phase v
  power : 0 < (value P i).energy
  rise : density ((fields P.2).chi i) < density ((fields (step P).2).chi i)

private theorem flow (w : ℝ) (a z : ℂ) :
    chiBondCurrent w (vec 0 z) (vec 0 0)
      (half (vec 0 0) (vec 0 (a*z))) (half (vec 0 0) (vec 0 z)) =
      w * Complex.normSq z * (a.re+1) := by
  simp [chiBondCurrent,realPair,c3Add,difference,half,vec,Fin.sum_univ_succ,
    Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

private theorem changeHalf (x y : ℂ) :
    half (vec 0 x) (vec 0 y) = half (vec 0 0) (vec 0 (y-x)) := by
  funext j
  fin_cases j <;> simp [half,vec]
  ring

theorem readPulse {P : Block} {i : ℤ} {T : ℂ} {p v : ℝ}
    (u : Complex.normSq T = 1) (hp : p ∈ domain) (b : amp ≤ v)
    (h : Head P i T p) (k : (step P).2.z i = tailZ T v)
    (e : quiet P (i+1)) (l : (step P).2.z (i+1) = Z T)
    (o : P.1.z i = 0 ∨ P.1.z i = beforeZ p T) : Measured P i T p v := by
  have pv : 7/10 < v := (bounds hp).2.2.2.1.trans_le b
  have nz := Zsize u
  have a : beatTag P i = (p:ℂ)^2 := by
    rw [(marks P i).2,h.a,h.b,Complex.star_def,Complex.conj_ofReal]
    ring
  have z : lineTag P i = Z T := (marks P i).1.trans h.z
  have w : lineTag (step P) i = tailZ T v := (marks _ _).1.trans k
  refine ⟨z,a,w,?_,?_,?_,?_⟩
  · have beta : beatTag (step P) i = (A p:ℂ)*((B p:ℂ)+Complex.I)*beatTag P i := by
      rw [(marks _ _).2,(h.clock u).1,(h.clock u).2,a,ac,bc]
      simp only [star_mul,star_neg,Complex.star_def,Complex.conj_ofReal]
      ring
    have bp : 0 < Complex.normSq (beatTag P i) := by
      rw [a,map_pow,Complex.normSq_ofReal]
      have := (bounds hp).1
      positivity
    have cp : star (beatTag P i) * beatTag (step P) i =
        ((Complex.normSq (beatTag P i)*A p:ℝ):ℂ) * ((B p:ℂ)+Complex.I) := by
      rw [beta,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,Complex.star_def]
      ring
    change (star (beatTag P i) * beatTag (step P) i).arg = _
    rw [cp,Complex.arg_ofReal_mul (mul_pos bp (constants hp).1) _,
      phaseSlope _ (by simpa using (constants hp).2.1)]
    simp [clk]
  · have cp : star (tailZ T v) * Z T =
        (Complex.normSq (Z T):ℂ)*((v:ℂ)+Complex.I*amp) := by
      rw [tailZ,star_mul,star_sub,star_mul,Complex.star_def,Complex.conj_ofReal,
        Complex.conj_I,Complex.conj_ofReal,Complex.normSq_eq_conj_mul_self]
      ring
    change (star (lineTag (step P) i) * lineTag P i).arg = _
    rw [z,w,cp,Complex.arg_ofReal_mul (by rw [nz]; norm_num) _,
      phaseSlope _ (by simp; linarith)]
    simp [phase]
  · have c : ∃ m : ℂ, P.1.z i = m*Z T ∧ m.re ≤ 0 := by
      rcases o with f|f
      · exact ⟨0,by simp [f],by simp⟩
      refine ⟨((deltaW-drag p:ℝ):ℂ) - ((amp:ℂ)-Complex.I*amp),?_,?_⟩
      · rw [f,beforeZ,tailZ]
        ring
      simp
      unfold amp
      linarith [(bounds hp).2.1,show 0 < deltaW by norm_num [deltaW]]
    obtain ⟨m,hm,neg⟩ := c
    have dir (d : C19Neighbor) (hd : c19Coord 0 d = 1) :
        0 < localPower axial (fields P.1) (fields P.2) (fields (step P).2) i d := by
      have rd (q : Amplitudes) (j : ℤ) : read (fields q) j = vec 0 (q.z j) := by
        funext g
        fin_cases g <;> simp [read,fields,optical,vec]
      simp only [localPower,rd,axial,hd,hm,h.z,h.before,k,e.2.1,l]
      rw [changeHalf (m*Z T),tailZ,← sub_mul,flow,nz]
      have cw : 0 < c19Weight d := by unfold c19Weight; split <;> norm_num
      apply mul_pos (by positivity)
      simp
      linarith
    simp only [value,sample]
    apply Finset.sum_pos'
    · intro d _
      split
      · exact (dir _ ‹_›).le
      exact le_rfl
    refine ⟨0,Finset.mem_univ _,?_⟩
    rw [ite_eq_left (show c19Coord 0 0 = 1 by decide)]
    exact dir 0 (by decide)
  · have inc : 1 < Complex.normSq ((v:ℂ) - Complex.I*amp) := by
      have x : Complex.normSq ((v:ℂ) - Complex.I*amp) = v^2+amp^2 := by
        simp [Complex.normSq_apply,pow_two]
      rw [x]
      have t : 72/100 < amp := by norm_num [amp,deltaW]
      nlinarith
    simp only [fields,Rising.densityVec,h.r,h.z,k,tailZ,map_mul,nz,map_zero]
    linarith [Complex.normSq_nonneg ((step P).2.r i)]

theorem sent {p : ℝ} {T : ℂ} (u : Complex.normSq T = 1) (hp : p ∈ domain)
    {N : ℕ} (n : 2 ≤ N) (s : ℤ) :
    Measured (launch s N T p) s T p amp := by
  obtain ⟨h,o,k,e,g,_⟩ := emit u (bounds hp).1 n s
  exact readPulse u hp le_rfl h k (e _ (by omega)) g.1.2.1 (Or.inr o)

theorem arrived {p : ℝ} {T : ℂ} (u : Complex.normSq T = 1) (hp : p ∈ domain)
    {N : ℕ} (n : 2 ≤ N) (s : ℤ) :
    Measured (run (launch s N T p) N) (s+N) T p (boost p N) := by
  obtain ⟨h,o,k,e⟩ := receive u (bounds hp).1 n s
  let P := run (launch s N T p) N
  let i := s+(N:ℤ)
  have b : amp ≤ boost p N := by
    have a : (2:ℝ) ≤ N := by exact_mod_cast n
    unfold boost
    linarith [(bounds hp).2.1,(bounds hp).2.2.1,mul_le_mul_of_nonneg_right a
      (by norm_num [deltaW] : 0 ≤ deltaW)]
  have c : psi P (i+1) = 0 := by
    cases N with
    | zero => omega
    | succ m =>
      have d := (travel u (bounds hp).1 n s m le_rfl).2 (s+↑(m+1)+1) (by omega)
      rw [deviceAt,ite_eq_right (by omega : s+↑(m+1)+1 ≠ s+↑(m+1)),emptyDial] at d
      exact d
  have l := blankStep (j:=i+1) (P:=P) (e _ (by unfold i; omega))
    (by rw [add_sub_cancel_right]; exact h.r) (e _ (by unfold i; omega)) (Or.inr c)
  rw [add_sub_cancel_right] at l
  exact readPulse u hp b h k (e _ (by omega)) (l.2.trans h.z) (Or.inl o)

theorem observed {P : Block} {i : ℤ} {T : ℂ} {p v : ℝ}
    (hp : p ∈ domain) (b : amp ≤ v) (m : Measured P i T p v) :
    valid (value P i) ∧ frequency (value P i) = phase v / clk p := by
  have a : 0 < amp := by norm_num [amp,deltaW]
  have h := a.trans_le b
  rw [valid,frequency,m.light,m.clock]
  exact ⟨⟨(constants hp).2.2,Real.arctan_pos.mpr (div_pos a h),m.power⟩,rfl⟩

end
end LeanDarkEnergy.Station.CircularSector.Pulse
