package RabinKarp;

public class RabinKarp {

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
    public static int computeHashRange(
            int[] s, int start, int length, int d, int q) {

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


    /*@
      @ public normal_behavior
      @ requires n >= 0;
      @ requires d >= 0 && q > 1;
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0;
      @              \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures 0 <= \result && \result < q;
      @ ensures \result == \dl_pow(d, n) % q;
      @ assignable \nothing;
      @*/
    public static int power(int n, int d, int q) {

        int result = 1 % q;

        /*@
          @ loop_invariant 0 <= i && i <= n;
          @ loop_invariant 0 <= result && result < q;
          @ loop_invariant result == \dl_pow(d, i) % q;
          @ assignable \nothing;
          @ decreases n - i;
          @*/
        for (int i = 0; i < n; i++) {
            mulNonNeg(result, d);
            modRange(result * d, q);

            //@ assert \dl_pow(d, i + 1) == d * \dl_pow(d, i);

            result = (result * d) % q;
        }

        return result;
    }


    /*@
      @ public normal_behavior
      @ requires 0 <= currentHash && currentHash < q;
      @ requires outgoing >= 0 && incoming >= 0;
      @ requires 0 <= pw && pw < q;
      @ requires d >= 0 && q > 1;
      @ ensures 0 <= \result && \result < q;
      @ ensures \result ==
      @   (((currentHash - ((outgoing * pw) % q) + q) % q)
      @       * d + incoming) % q;
      @ assignable \nothing;
      @*/
    public static int rollHash(
            int currentHash, int outgoing, int incoming,
            int pw, int d, int q) {

        mulNonNeg(outgoing, pw);
        modRange(outgoing * pw, q);

        int removed = (outgoing * pw) % q;

        int normalized = (currentHash - removed + q) % q;

        mulNonNeg(normalized, d);
        modRange(normalized * d + incoming, q);

        int nextHash = (normalized * d + incoming) % q;

        return nextHash;
    }


    /*@
      @ public normal_behavior
      @ requires text != null && pattern != null;
      @ requires 0 <= s;
      @ requires s + pattern.length <= text.length;
      @ ensures \result <==>
      @   (\forall int i; 0 <= i && i < pattern.length;
      @       pattern[i] == text[s + i]);
      @ assignable \nothing;
      @*/
    public static boolean matchesAt(
            int[] text, int[] pattern, int s) {

        /*@
          @ loop_invariant 0 <= i && i <= pattern.length;
          @ loop_invariant
          @   (\forall int k; 0 <= k && k < i;
          @       pattern[k] == text[s + k]);
          @ assignable \nothing;
          @ decreases pattern.length - i;
          @*/
        for (int i = 0; i < pattern.length; i++) {
            if (pattern[i] != text[s + i]) {
                return false;
            }
        }

        return true;
    }


    /*@
      @ public normal_behavior
      @ requires text != null && pattern != null;
      @ requires pattern.length >= 1;
      @ requires d >= 0 && q > 1;
      @ requires (\forall int k; 0 <= k && k < text.length;
      @              text[k] >= 0);
      @ requires (\forall int k; 0 <= k && k < pattern.length;
      @              pattern[k] >= 0);
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0;
      @              \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures \result == -1 ||
      @   (0 <= \result &&
      @    \result + pattern.length <= text.length &&
      @    (\forall int i; 0 <= i && i < pattern.length;
      @        text[\result + i] == pattern[i]));
      @ ensures \result >= 0 ==>
      @   (\forall int k; 0 <= k && k < \result;
      @       !(\forall int i; 0 <= i && i < pattern.length;
      @           text[k + i] == pattern[i]));
      @ ensures \result == -1 ==>
      @   (\forall int k; 0 <= k &&
      @       k + pattern.length <= text.length;
      @       !(\forall int i; 0 <= i && i < pattern.length;
      @           text[k + i] == pattern[i]));
      @ assignable \nothing;
      @*/
    public static int rabinKarpCore(
            int[] text, int[] pattern, int d, int q) {

        if (pattern.length > text.length) {
            return -1;
        }

        int pw = power(pattern.length - 1, d, q);

        int patternHash = computeHashRange(
                pattern, 0, pattern.length, d, q);

        int windowHash = computeHashRange(
                text, 0, pattern.length, d, q);

        /*@
          @ loop_invariant 0 <= s &&
          @   s <= text.length - pattern.length + 1;
          @ loop_invariant 0 <= windowHash && windowHash < q;
          @ loop_invariant 0 <= patternHash && patternHash < q;
          @ loop_invariant 0 <= pw && pw < q;
          @ loop_invariant
          @   (\forall int k; 0 <= k && k < s;
          @       !matchesAt(text, pattern, k));
          @ assignable \nothing;
          @ decreases text.length - pattern.length + 1 - s;
          @*/
        for (int s = 0;
             s <= text.length - pattern.length;
             s++) {

            if (patternHash == windowHash) {
                if (matchesAt(text, pattern, s)) {
                    return s;
                }
            }

            if (s < text.length - pattern.length) {
                windowHash = rollHash(
                        windowHash,
                        text[s],
                        text[s + pattern.length],
                        pw,
                        d,
                        q);
            }
        }

        return -1;
    }
}