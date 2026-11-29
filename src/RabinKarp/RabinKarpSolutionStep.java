package RabinKarp;

public class RabinKarpSolutionStep {

    /*@
      @ public normal_behavior
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length <= s.length;
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0; \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures \result == (\sum int j; 0 <= j && j < length;
      @            s[start + j] * \dl_pow(d, length - 1 - j));
      @ accessible s[*];
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ int computeInitialHash(int[] s, int start, int length, int d) {
        int hash = 0;

        /*@
          @ loop_invariant 0 <= i && i <= length;
          @ loop_invariant hash * \dl_pow(d, length - i)
          @     == (\sum int j; 0 <= j && j < i;
          @            s[start + j] * \dl_pow(d, length - 1 - j));
          @ assignable \nothing;
          @ decreases length - i;
          @*/
        for (int i = 0; i < length; i++) {
            //@ assert \dl_pow(d, length - i) == d * \dl_pow(d, length - 1 - i);
            hash = hash * d + s[start + i];
        }
        return hash;
    }
}