import Branches.Valuation

namespace Branches
open Near

private theorem orderAux {g : Nat} (hg : 1 < g) (i : Nat) (hi : 0 < i)
    (hm : 4^i % g = 1) :
    ∃ r, 0 < r ∧ 4^r % g = 1 ∧ ∀ t, 4^t % g = 1 → r ∣ t := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases sm : ∃ k, 0 < k ∧ k < i ∧ 4^k % g = 1
    · obtain ⟨k,hk,hl,h⟩ := sm
      exact ih k hl hk h
    refine ⟨i,hi,hm,fun t ht => Nat.dvd_of_mod_eq_zero ?_⟩
    have hh : 4^(t%i) % g = 1 := by
      calc
        _ = 4^(t%i+i*(t/i)) % g := by
          rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (4^i),hm,
            Nat.one_pow,Nat.mod_eq_of_lt hg,Nat.mul_one,Nat.mod_mod]
        _ = 1 := by rw [Nat.mod_add_div]; exact ht
    exact Nat.eq_zero_of_not_pos (fun h => sm ⟨_,h,Nat.mod_lt _ hi,hh⟩)

private theorem mersenneDvd {r i : Nat} (d : r ∣ i) :
    2^r-1 ∣ 2^i-1 := by
  obtain ⟨j,rfl⟩ := d
  rw [Nat.pow_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    have e := Nat.two_pow_pos r
    have h := Nat.pow_pos (n := j) e
    rw [Nat.pow_succ,show (2^r)^j * 2^r - 1 =
      ((2^r)^j-1)*2^r + (2^r-1) by
        rw [Nat.sub_mul,Nat.one_mul]
        have := Nat.mul_le_mul_right (2^r) h
        omega]
    exact Nat.dvd_add (Nat.dvd_mul_right_of_dvd ih _) (Nat.dvd_refl _)

private theorem coprimeTwoApart {x : Nat} (ho : ¬ 2 ∣ x) : Nat.Coprime x (x+2) := by
  let w := Nat.gcd x (x+2)
  have h : w ∣ x := Nat.gcd_dvd_left _ _
  have e : w ∣ 2 := (Nat.dvd_add_iff_right h).mpr (Nat.gcd_dvd_right _ _)
  have b := Nat.le_of_dvd (by decide : 0 < 2) e
  have l : 0 < w := Nat.gcd_pos_of_pos_right _ (by omega)
  have hn : w ≠ 2 := fun eq => ho (eq ▸ h)
  change w = 1
  omega

/-- A large common factor would force a small Mersenne divisor of the odd part. -/
theorem smallGcd {h s A m : Nat} (hR : 8 ≤ 2^h) (hA : A+1 = 2^h*2^s)
    (hd : A ∣ m*(2^h+1))
    (low : ∀ z, 1 < z → z ∣ m → 2^h ≤ 2*z ∧ A < (2^s+1)*z) :
    Nat.gcd A (2^h+1) = 1 ∨ Nat.gcd A (2^h+1) = 3 := by
  let g := Nat.gcd A (2^h+1)
  have dg : g ∣ A := Nat.gcd_dvd_left _ _
  have dq : g ∣ 2^h+1 := Nat.gcd_dvd_right _ _
  have gp : 0 < g := Nat.gcd_pos_of_pos_right A (by omega)
  have hh : 0 < h := by cases h <;> simp_all
  have even : 2 ∣ 2^h := head_dvd hh
  have gh : ¬ 2 ∣ g := fun e => by have := Nat.dvd_trans e dq; omega
  change g = 1 ∨ g = 3
  by_cases b : g ≤ 3
  · omega
  have om : 1 % g = 1 := Nat.mod_eq_of_lt (by omega)
  have step : ∀ j, g ∣ 2^j + 1 ∨ g ∣ 2^j - 1 → 4^j % g = 1 := by
    intro j hj
    have hp := Nat.two_pow_pos j
    have d : g ∣ (2^j+1)*(2^j-1) := hj.elim
      (fun e => Nat.dvd_mul_right_of_dvd e _) (fun e => Nat.dvd_mul_left_of_dvd e _)
    have eq : 4^j = (2^j+1)*(2^j-1)+1 := by
      rw [show 4 = (2:Nat)^2 by decide,← Nat.pow_mul,Nat.mul_comm 2 j,Nat.pow_mul]
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hp
      rw [hx,Nat.add_sub_cancel_left]; grind
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,om,Nat.zero_add,om]
  obtain ⟨r,hr,er,div⟩ := orderAux (by omega : 1 < g) h hh (step h (.inl dq))
  have dr := div h (step h (.inl dq))
  have ea : 2^(h+s)-1 = A := by rw [Nat.pow_add,← hA,Nat.add_sub_cancel]
  have ds := div (h+s) (step _ (.inr (ea.symm ▸ dg)))
  have r2 : 2 ≤ r := by
    by_cases e : r = 1
    · rw [e,Nat.pow_one] at er; have := Nat.mod_eq_of_lt (show 4 < g by omega); omega
    omega
  have dm := mersenneDvd dr
  have da := mersenneDvd ds
  rw [ea] at da
  have c := coprimeTwoApart (x := 2^h-1) (by omega)
  rw [show 2^h-1+2=2^h+1 by omega] at c
  have z := (Nat.Coprime.coprime_dvd_left dm c).dvd_of_dvd_mul_right (Nat.dvd_trans da hd)
  have pr := Nat.pow_le_pow_right (by decide : 0 < 2) r2
  have l := low _ (by omega) z
  have rh : r = h := by
    have := Nat.le_of_dvd hh dr
    by_cases e : r+1 ≤ h
    · have ht := Nat.pow_le_pow_right (by decide : 0 < 2) e
      rw [Nat.pow_succ] at ht; omega
    omega
  subst r
  have sh := (Nat.dvd_add_iff_right (Nat.dvd_refl h)).mpr ds
  by_cases es : s = 0
  · rw [es,Nat.pow_zero,Nat.mul_one] at hA
    have dz : g ∣ 2 := (Nat.dvd_add_iff_right dg).mpr (by
      rw [show A+2 = 2^h+1 by omega]; exact dq)
    have := Nat.le_of_dvd (by decide : 0 < 2) dz
    omega
  have st := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_of_dvd (show 0 < s by omega) sh)
  have e := l.2
  rw [Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^s)] at e
  omega

theorem powerOnly {x b y : Nat} (px : Prime x) (hy : 0 < y) (hd : y ∣ x^b) :
    ∃ i, y = x^i := by
  obtain ⟨i,t,et,ht,nt⟩ := extract_power px hy
  by_cases e : t = 1
  · exact ⟨i,by rw [et,e,Nat.mul_one]⟩
  obtain ⟨z,pz,dz⟩ := prime_factor (show 2 ≤ t by omega)
  have dd : z ∣ y := by rw [et]; exact Nat.dvd_mul_left_of_dvd dz _
  exact False.elim (nt ((pz.eq_of_dvd px (prime_of_power pz (Nat.dvd_trans dd hd))) ▸ dz))

theorem support {p q b c B : Nat} (pp : Prime p) (pq : Prime q)
    (hb : 0 < B) (d : B ∣ p^b * q^c) : ∃ i j, B = p^i*q^j := by
  obtain ⟨i,t,e,h,n⟩ := extract_power pp hb
  have dt : t ∣ p^b*q^c := Nat.dvd_trans (by rw [e]; exact Nat.dvd_mul_left _ _) d
  have co : Nat.Coprime t p := by
    have hh := Nat.gcd_pos_of_pos_left p h
    by_cases k : 2 ≤ t.gcd p
    · obtain ⟨r,pr,dr⟩ := prime_factor k
      have er := pr.eq_of_dvd pp (Nat.dvd_trans dr (Nat.gcd_dvd_right _ _))
      exact False.elim (n (er ▸ Nat.dvd_trans dr (Nat.gcd_dvd_left _ _)))
    unfold Nat.Coprime
    omega
  obtain ⟨j,hj⟩ := powerOnly pq h (Nat.Coprime.dvd_of_dvd_mul_left
    (Nat.gcd_pow_right_of_gcd_eq_one co) dt)
  exact ⟨i,j,by rw [e,hj]⟩

private theorem powerOdd {x : Nat} (hx : ¬ 2 ∣ x) (k : Nat) :
    ∃ u, x^(2*k) = 1 + 2*(x+1)*u := by
  have eq : x^2 = 1 + 2*(x+1)*(x/2) := by
    have e : x = 2*(x/2)+1 := by omega
    let z := x/2
    change x^2 = 1+2*(x+1)*z
    rw [show x = 2*z+1 from e]; grind
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u*x^2+x/2,by rw [Nat.mul_add,Nat.pow_add,hu]; grind⟩

private theorem pure {x i N : Nat} (hx : ¬2 ∣ x) (large : 32 ≤ x)
    (hn : 2 ≤ N) (eq : x^i+1 = 2^N) : x^i = x := by
  have h4 := Nat.pow_dvd_pow 2 hn
  rw [← eq] at h4
  change 4 ∣ x^i+1 at h4
  obtain ⟨u,hu⟩ := powerOdd hx (i/2)
  by_cases e : 2*(i/2) = i
  · rw [e] at hu
    have dv : 4 ∣ 2*(x+1)*u := Nat.dvd_mul_right_of_dvd
      (Nat.mul_dvd_mul (Nat.dvd_refl 2) (show 2 ∣ x+1 by omega)) _
    omega
  have h1 : x^i+1 = (1+2*u*x)*(x+1) := by
    conv => lhs; rw [show i = 2*(i/2)+1 by omega,Nat.pow_succ,hu]
    grind
  have d := cancelOdd (by rw [Nat.mul_assoc]; omega : ¬ 2 ∣ (1+2*u*x)) (show 2^N ∣ (1+2*u*x)*(x+1) by
    rw [← h1,eq]; exact Nat.dvd_refl _)
  have := Nat.le_of_dvd (by omega : 0 < x+1) d
  have := Nat.le_pow (a := x) (show 0 < i by omega)
  omega

private theorem largeFactor {x y z i : Nat} (pp : Prime x)
    (hy : 3 < y) (eq : y*z = 3*x^i) : x ∣ y := by
  by_cases d : x ∣ y
  · exact d
  have e : Nat.Coprime y x := by
    have hp := Nat.gcd_pos_of_pos_left x (show 0 < y by omega)
    by_cases k : 2 ≤ y.gcd x
    · obtain ⟨r,pr,dr⟩ := prime_factor k
      have er := pr.eq_of_dvd pp (Nat.dvd_trans dr (Nat.gcd_dvd_right _ _))
      exact False.elim (d (er ▸ Nat.dvd_trans dr (Nat.gcd_dvd_left _ _)))
    unfold Nat.Coprime; omega
  have dy : y ∣ 3*x^i := by rw [← eq]; exact Nat.dvd_mul_right _ _
  have := Nat.le_of_dvd (by decide : 0 < 3) (Nat.Coprime.dvd_of_dvd_mul_right
    (Nat.gcd_pow_right_of_gcd_eq_one e) dy)
  omega

theorem oneBase {g x i A N : Nat} (hg : g = 1 ∨ g = 3)
    (pp : Prime x) (ho : ¬ 2 ∣ x) (hx : 32 ≤ x)
    (hA : 64 ≤ A+1) (hn : A+1 = 2^N) (eq : A = g*x^i) : A = x := by
  have n : 6 ≤ N := powCompare (by rw [← hn]; exact hA)
  rcases hg with h|h
  · rw [h,Nat.one_mul] at eq
    rw [eq]
    exact pure ho hx (N := N) (by omega) (by omega)
  rw [h] at eq
  have ne : 2*(N/2) = N := by
    by_cases hh : 2*(N/2) = N
    · exact hh
    have hm : 2^N%3 = 2 := by
      rw [show N = 2*(N/2)+1 by omega,Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,
          Nat.pow_mod (2^2),show 2^2%3=1 by decide,Nat.one_pow]
    omega
  let z := 2^(N/2)
  have hl : 8 ≤ z := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ N/2 by omega)
  have zz : z^2 = A+1 := by unfold z; rw [← Nat.pow_mul,Nat.mul_comm,ne,hn]
  have e : (z-1)*(z+1)=3*x^i := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,← Nat.pow_two,zz]
    omega
  have u := largeFactor pp (by omega : 3 < z-1) e
  have v := largeFactor pp (by omega : 3 < z+1) ((Nat.mul_comm _ _).trans e)
  have w := (Nat.dvd_add_iff_right u).mpr (show x ∣ z-1+2 by
    rw [show z-1+2=z+1 by omega]; exact v)
  have := Nat.le_of_dvd (by decide : 0 < 2) w
  omega

end Branches
