import OMAReductions.R_oeis_a006884_R1_H3_R1_H1_R1

-- Step oeis-a006884.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a006884.R1.H3.R1.H1.R1
-- Credit: @wholien
-- H1 := ∀ n : ℕ, 65536 ≤ n → n ≤ 66536 → n % 16 = 15 → n / 65536 % 4 = 0 →     (0xcffffffffbffffdffffffadefffefbdefefbfbf7fbffffefbdfffefffecdff7efbe6dfeefbdfffdfedfbdefefbfefbfffffff7edfff9dff6effffecfffaefefffefeffffffbfdfdfefdfdefefbfffbffeaffff9ffffffffeb8dffaffffcdffefdfdfffeffbdfffcfffeffef2fffcfbfffffeffefffbffeffffffdefeeeedfffffbffffeffedcfedfffbffecefffffbfffefffbb6fffefff7fbbffadfff8ffffffe4fdffffbfffbdffbfbfefefffefbffeffdffafffdffbeeeffffaffffeff6feffdfdff7ffefffdfff9ffefeffbef3fffaffdffffefffffffff7fef6ffcfffeffffbfefffbfdffdfffffdaeefefcfbfffffaffefffbffffbffeefefffecff7ffefffdfd7ffefffdbfefefedeffdffbfef8fffbf7ffbfeefffffffefffbcfffffdfefdff7fb8fffdefffafef6fb7edbffbbfffbeffffcfffaeffffeefff0ffeffeffffafeffffffdfffdffefceffbfbfffacfffdffffffff7fefffadfef8fffefeaffffffdbffffdfffeefefeff7cdaefbfdefbefffbdefefffdffeeffeef7fffffb8fffffffefedffffffed6fefffbffaefdfbf6fffdfffffffffeeeffcefbdfffcfdfffdbffffdffbfbfefcfffafadfffefffcffffff7aeeafffefffbeffefffffffffffffdffdeffdffeeefffffafffaffbffffefffeefeffbfef7ffcffbcfffffffdffbffffdfeeffdefefffcfbfbdff2ffeefebffffffffefefffeefffff : ℕ).testBit (n / 16 % 4096) = true → ∃ k : ℕ, collatz^[k] n = 1

theorem OMA.solution : OMA.R_oeis_a006884_R1_H3_R1_H1_R1.H1 := by
  intro n lo hi _ h
  have hq : n / 65536 = 1 := by omega
  rw [hq] at h
  contradiction
