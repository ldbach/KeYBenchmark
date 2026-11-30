
package RabinKarp;

public class RabinKarp {

    /*@
      @ public normal_behavior
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length <= s.length;
      @ requires d >= 1;
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0;
      @     \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures \result == (\sum int j; 0 <= j && j < length;
      @     s[start + j] * \dl_pow(d, length - 1 - j));
      @ accessible s[*];
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ int computeHashWithWeights(
            int[] s, int start, int length, int d) {

        int hash = 0;

        /*@
          @ loop_invariant 0 <= i && i <= length;
          @ loop_invariant hash * \dl_pow(d, length - i)
          @     == (\sum int j; 0 <= j && j < i;
          @         s[start + j] * \dl_pow(d, length - 1 - j));
          @ assignable \nothing;
          @ decreases length - i;
          @*/
        for (int i = 0; i < length; i++) {
            //@ assert \dl_pow(d, length - i) == d * \dl_pow(d, length - 1 - i);
            hash = hash * d + s[start + i];
        }

        return hash;
    }


    /*@
      @ public normal_behavior
      @ requires q > 1;
      @ ensures \result == hash % q;
      @ assignable \nothing;
      @*/
    public static int applyModulo(int hash, int q) {
        return hash % q;
    }


    /*@
      @ public normal_behavior
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length <= s.length;
      @ requires d >= 1;
      @ requires q > 0;
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0;
      @     \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures \result ==
      @     (\sum int j; 0 <= j && j < length;
      @         s[start + j] * \dl_pow(d, length - 1 - j)) % q;
      @ assignable \nothing;
      @*/
    public static int computeHash(
            int[] s, int start, int length, int d, int q) {

        int hash = computeHashWithWeights(s, start, length, d);

        return applyModulo(hash, q);
    }


    /*@
      @ public normal_behavior
      @ requires true;
      @ ensures \result ==
      @     (currentHash - outgoing * pw) * d + incoming;
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ int rollHashWithWeights(
            int currentHash, int outgoing,
            int incoming, int pw, int d) {

        return (currentHash - outgoing * pw) * d + incoming;
    }


    /*@
      @ public normal_behavior
      @ requires q > 0;
      @ ensures \result ==
      @     rollHashWithWeights(
      @         currentHash, outgoing, incoming, pw, d) % q;
      @ assignable \nothing;
      @*/
    public static /*@ pure @*/ int rollHash(
            int currentHash, int outgoing,
            int incoming, int pw, int d, int q) {

        return rollHashWithWeights(
                currentHash, outgoing, incoming, pw, d) % q;
    }


    /*@
      @ public normal_behavior
      @ requires text != null && pattern != null;
      @ requires 0 <= s;
      @ requires s + pattern.length <= text.length;
      @ ensures \result <==>
      @     (\forall int i;
      @         0 <= i && i < pattern.length;
      @         pattern[i] == text[s + i]);
      @ assignable \nothing;
      @*/
    private static boolean matchesAt(
            int[] text, int[] pattern, int s) {

    /*@
      @ loop_invariant 0 <= i && i <= pattern.length;
      @ loop_invariant (\forall int k;
      @     0 <= k && k < i;
      @     pattern[k] == text[s + k]);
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
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length + 1 <= s.length;
      @ requires d >= 1;
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0;
      @     \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures
      @   (\sum int j; 0 <= j && j < length;
      @       s[start + 1 + j] * \dl_pow(d, length - 1 - j))
      @   ==
      @   d * ((\sum int j; 0 <= j && j < length;
      @             s[start + j] * \dl_pow(d, length - 1 - j))
      @          - s[start] * \dl_pow(d, length - 1))
      @   + s[start + length];
      @ assignable \nothing;
      @*/
    public static void rollLemma(int[] s, int start, int length, int d) {

        int i = 0;

        //@ assert \dl_pow(d, length) == d * \dl_pow(d, length - 1);

        /*@
          @ loop_invariant 0 <= i && i <= length;
          @ loop_invariant
          @   (\sum int j; 0 <= j && j < i;
          @       s[start + 1 + j] * \dl_pow(d, length - 1 - j))
          @   ==
          @   d * ((\sum int j; 0 <= j && j < i;
          @             s[start + j] * \dl_pow(d, length - 1 - j))
          @          - s[start] * \dl_pow(d, length - 1))
          @   + s[start + i] * \dl_pow(d, length - i);
          @ assignable \nothing;
          @ decreases length - i;
          @*/
        while (i < length) {
            //@ assert \dl_pow(d, length - i) == d * \dl_pow(d, length - 1 - i);
            i++;
        }
    }


    /*@
      @ public normal_behavior
      @ requires s != null && 0 <= start && length >= 1;
      @ requires start + length + 1 <= s.length;
      @ requires d >= 1;
      @ requires q > 1;
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0;
      @     \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures
      @   (\sum int j; 0 <= j && j < length;
      @       s[start + 1 + j] * \dl_pow(d, length - 1 - j)) % q
      @   ==
      @   (d * ((\sum int j; 0 <= j && j < length;
      @       s[start + j] * \dl_pow(d, length - 1 - j))
      @       - s[start] * \dl_pow(d, length - 1))
      @       + s[start + length]) % q;
      @ assignable \nothing;
      @*/
    public static void rollModuloLemma(
            int[] s, int start, int length, int d, int q) {
        rollLemma(s, start, length, d);
    }

    /*@
      @ public normal_behavior
      @ requires n >= 0;
      @ requires d >= 1;
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0;
      @     \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures \result == \dl_pow(d, n);
      @ assignable \nothing;
      @*/
    public static int power(int n, int d) {

        int r = 1;

        /*@
          @ loop_invariant 0 <= i && i <= n;
          @ loop_invariant r == \dl_pow(d, i);
          @ assignable \nothing;
          @ decreases n - i;
          @*/
        for (int i = 0; i < n; i++) {
            //@ assert \dl_pow(d, i + 1) == d * \dl_pow(d, i);
            r = r * d;
        }

        return r;
    }

    /*@
      @ public normal_behavior
      @ requires text != null && pattern != null;
      @ requires pattern.length >= 1;
      @ requires d >= 1 && q > 0;
      @ requires \dl_pow(d, 0) == 1;
      @ requires (\forall int e; e >= 0;
      @     \dl_pow(d, e + 1) == d * \dl_pow(d, e));
      @ ensures \result == -1 || \result <= text.length - pattern.length;
      @ ensures \result != -1 ==>
      @     (\forall int i;
      @         0 <= i && i < pattern.length;
      @         pattern[i] == text[\result + i]);
      @ ensures \result == -1 ==>
      @     (\forall int s;
      @         0 <= s && s <= text.length - pattern.length;
      @         !(\forall int i;
      @             0 <= i && i < pattern.length;
      @             pattern[i] == text[s + i]));
      @ ensures \result != -1 ==>
      @     (\forall int s; 0 <= s && s < \result;
      @         !(\forall int i;
      @             0 <= i && i < pattern.length;
      @             pattern[i] == text[s + i]));
      @ assignable \nothing;
      @*/
    public static int rabinKarpCore(
            int[] text, int[] pattern, int d, int q) {

        if (pattern.length > text.length) {
            return -1;
        }

        int pw = power(pattern.length - 1, d);

        int patternHash =
                computeHash(pattern, 0, pattern.length, d, q);

        int windowHash =
                computeHash(text, 0, pattern.length, d, q);

        /*@
          @ loop_invariant 0 <= s &&
          @     s <= text.length - pattern.length + 1;
          @ loop_invariant pw == \dl_pow(d, pattern.length - 1);
          @ loop_invariant patternHash ==
          @     (\sum int j; 0 <= j && j < pattern.length;
          @         pattern[j] * \dl_pow(d, pattern.length - 1 - j)) % q;
          @ loop_invariant s + pattern.length <= text.length ==>
          @     windowHash ==
          @     (\sum int j; 0 <= j && j < pattern.length;
          @         text[s + j] * \dl_pow(d, pattern.length - 1 - j)) % q;
          @ loop_invariant (\forall int k; 0 <= k && k < s;
          @     !(\forall int i;
          @         0 <= i && i < pattern.length;
          @         pattern[i] == text[k + i]));
          @ assignable \nothing;
          @ decreases text.length - pattern.length - s + 1;
          @*/
        for (int s = 0; s <= text.length - pattern.length; s++) {

            if (patternHash == windowHash &&
                    matchesAt(text, pattern, s)) {
                return s;
            }

            if (s < text.length - pattern.length) {

                rollModuloLemma(text, s, pattern.length, d, q);

                windowHash = rollHash(
                        windowHash,
                        text[s],
                        text[s + pattern.length],
                        pw,
                        d,
                        q
                );
            }
        }

        return -1;
    }
}