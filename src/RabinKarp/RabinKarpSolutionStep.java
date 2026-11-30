package RabinKarp;

public class RabinKarpSolutionStep {

    /*@
      @ public normal_behavior
      @ requires a >= 0 && b >= 0;
      @ ensures a * b >= 0;
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ void mulNonNeg(int a, int b) {
    }

    /*@
      @ public normal_behavior
      @ requires q > 1 && a >= 0;
      @ ensures 0 <= a % q && a % q < q;
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ void modRange(int a, int q) {
    }

    /*@
      @ public normal_behavior
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length <= s.length;
      @ requires d >= 0 && q > 1;
      @ requires (\forall int k; 0 <= k && k < s.length; s[k] >= 0);
      @ ensures 0 <= \result && \result < q;
      @ assignable \nothing;
      @*/
    public static int computeHash(int[] s, int start, int length, int d, int q) {
        int hash = 0;

        /*@
          @ loop_invariant 0 <= i && i <= length;
          @ loop_invariant 0 <= hash && hash < q;
          @ assignable \nothing;
          @ decreases length - i;
          @*/
        for (int i = 0; i < length; i++) {
            mulNonNeg(hash, d);
            modRange(hash * d + s[start + i], q);
            hash = (hash * d + s[start + i]) % q;
        }
        return hash;
    }
}