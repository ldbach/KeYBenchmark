package RabinKarp;

public class RabinKarpSolutionStep {

    /*@
      @ public normal_behavior
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length <= s.length;
      @ requires d >= 0 && q > 1;
      @ requires (\forall int k; 0 <= k && k < s.length; s[k] >= 0);
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0; \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures \result == \dl_mod((\sum int j; 0 <= j && j < length;
      @            s[start + j] * \dl_pow(d, length - 1 - j)), q);
      @ accessible s[*];
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ int computeInitialHash(int[] s, int start, int length, int d, int q) {
        int hash = 0;
        //@ ghost int P = 0;
        //@ ghost int m = 0;

        /*@
          @ loop_invariant 0 <= i && i <= length;
          @ loop_invariant P == (\sum int j; 0 <= j && j < i;
          @            s[start + j] * \dl_pow(d, i - 1 - j));
          @ loop_invariant P >= 0;
          @ loop_invariant 0 <= hash && hash < q;
          @ loop_invariant P == q * m + hash;
          @ assignable \nothing;
          @ decreases length - i;
          @*/
        for (int i = 0; i < length; i++) {
            //@ set m = d * m + (d * hash + s[start + i]) / q;
            //@ set P = d * P + s[start + i];
            hash = (d * hash + s[start + i]) % q;
        }
        return hash;
    }
}