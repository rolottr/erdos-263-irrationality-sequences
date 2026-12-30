#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint32_t;
using Wide = std::uint64_t;
using Nat = std::vector<Word>;
using Double = __uint128_t;

void trim(Nat &x) {
    while (x.size() > 1 && x.back() == 0) x.pop_back();
}

Nat times(const Nat &x, const Nat &y) {
    Nat z(x.size() + y.size());
    for (size_t i = 0; i < x.size(); ++i) {
        Wide carry = 0;
        for (size_t j = 0; j < y.size(); ++j) {
            Wide t = Wide(x[i]) * y[j] + z[i+j] + carry;
            z[i+j] = Word(t);
            carry = t >> 32;
        }
        z[i+y.size()] = Word(carry);
    }
    trim(z);
    return z;
}

Nat plus(Nat x, Wide a) {
    for (size_t i = 0; a; ++i) {
        if (i == x.size()) x.push_back(0);
        Double t = Double(a) + x[i];
        x[i] = Word(t);
        a = Wide(t >> 32);
    }
    return x;
}

Nat divide(Nat x, Wide a) {
    Double carry = 0;
    for (size_t i = x.size(); i-- > 0;) {
        Double t = (carry << 32) + x[i];
        x[i] = Word(t / a);
        carry = t % a;
    }
    if (carry != 0) {
        std::cerr << "inexact division\n";
        std::exit(10);
    }
    trim(x);
    return x;
}

void emit(const Nat &x) {
    std::cout << std::hex << x.back();
    for (size_t i = x.size()-1; i-- > 0;)
        std::cout << std::setw(8) << std::setfill('0') << x[i];
    std::cout << '\n';
}

Wide height(int i) {
    Wide p = i % 2 ? 1013 : 1009;
    return p*p*p*p*p*p;
}

int main() {
    std::string hex;
    if (!(std::cin >> hex) || hex.size() > 200) return 2;
    Nat d{0};
    for (char c : hex) {
        auto n = std::string("0123456789abcdef").find(c);
        if (n > 15) return 2;
        d = plus(times(d, Nat{16}), n);
    }
    emit(d);
    for (int i = 0; i < 7; ++i) {
        Nat b = divide(plus(d, height(i+1)), height(i));
        emit(b);
        d = times(d, b);
    }
    emit(divide(d, height(7)));
}
