// C++17. Enumerate unrestricted eight-color cores; then test the weakened motif.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Column = std::array<int,4>;
using Word = std::vector<Column>;
using Radii = std::array<int,10>;
using Limits = std::array<Column,10>;
const Radii standard{0,1,2,3,4,5,6,7,8,9};
const Radii relaxed{0,1,2,3,4,4,6,6,8,9};

int row_distance(int r, int s) {
    int diff = std::abs(r-s);
    return std::min(diff, 4-diff);
}

// earliest[i][s] is the first column in which row s may next receive i.
void record(Limits& earliest, int j, int r, int i, const Radii& rho) {
    for (int s=0; s<4; ++s)
        earliest[i][s] = std::max(earliest[i][s], j+rho[i]+1-row_distance(r,s));
}

using Counts = std::vector<std::uint64_t>;
template<class Visit>
void enumerate(Word& board, int j, int r, int palette, const Radii& rho,
               Limits& earliest, Counts& counts, const Visit& finished) {
    if (j == static_cast<int>(board.size())) {
        finished(board);
        return;
    }
    if (r == 4) {
        ++counts[j];
        enumerate(board, j+1, 0, palette, rho, earliest, counts, finished);
        return;
    }
    for (int i=1; i<=palette; ++i) {
        if (j < earliest[i][r]) continue;
        auto saved = earliest[i];
        board[j][r] = i;
        record(earliest, j, r, i, rho);
        enumerate(board, j, r+1, palette, rho, earliest, counts, finished);
        earliest[i] = saved;
    }
}

using Symmetry = std::array<int,3>;  // row sign, row offset, reversal flag
std::map<Word,Symmetry> orbit(const Word& w) {
    std::map<Word,Symmetry> images;
    for (int sign : {-1,1})
        for (int offset=0; offset<4; ++offset) {
            Word v=w;
            for (std::size_t j=0; j<w.size(); ++j)
                for (int r=0; r<4; ++r)
                    v[j][r]=w[j][(offset+sign*r+4)%4];
            images.emplace(v, Symmetry{sign,offset,0});
            std::reverse(v.begin(),v.end());
            images.emplace(v, Symmetry{sign,offset,1});
        }
    return images;
}

// A zero is an unassigned site and imposes no constraint.
Word motif(int a, int b) {
    return {{a,0,b,1}, {1,3,1,2}, {9-a,1,13-b,1}, {1,2,1,3},
            {8,1,a,1}, {1,3,1,2}, {b,0,9-a,1}};
}

bool matches(const Word& w, int start, const Word& m) {
    for (std::size_t j=0; j<m.size(); ++j)
        for (int r=0; r<4; ++r)
            if (m[j][r] && m[j][r]!=w[start+j][r]) return false;
    return true;
}

void print_word(const Word& w) {
    for (const auto& col : w) {
        for (int v : col) std::cout << v;
        std::cout << ' ';
    }
}

void check_cores() {
    Word board(8);
    Limits earliest{};
    Counts counts(8);
    std::map<Word,int> classes;
    enumerate(board,0,0,8,standard,earliest,counts,[&](const Word& w) {
        auto images=orbit(w);
        ++classes[images.begin()->first];
    });
    if (counts!=Counts{1764,176880,555920,375552,116448,42464,10064,448}
        || classes.size()!=28) throw std::logic_error("core or prefix count");
    std::cout << "Eight-color prefixes:";
    for (auto n:counts) std::cout << ' ' << n;
    std::cout << "\nRepresentatives and witnesses: read original row (d+sign*r) mod 4, "
                 "reverse columns if rev=1, then start at j (zero-based).\n";
    for (const auto& item:classes) {
        const auto images=orbit(item.first);
        std::set<std::array<int,6>> witnesses;
        for (const auto& [v, transform]:images)
            for (int start:{0,1}) for (int a:{4,5}) for (int b:{6,7})
                if (matches(v,start,motif(a,b)))
                    witnesses.insert({a,b,transform[0],transform[1],transform[2],start});
        if (item.second!=static_cast<int>(images.size()) || witnesses.empty())
            throw std::logic_error("uncovered core or incomplete orbit");
        print_word(item.first);
        const auto& p=*witnesses.begin();
        std::cout << " orbit=" << item.second << " motif=(" << p[0] << ',' << p[1]
                  << ") sign=" << p[2] << " d=" << p[3] << " rev=" << p[4]
                  << " j=" << p[5] << '\n';
    }
}

// Check the last five-column table against the words themselves.
void check_extensions() {
    Word board=motif(4,6);
    Limits earliest{};
    for (int j=0; j<7; ++j) for (int r=0; r<4; ++r)
        if (int i=board[j][r]) record(earliest,j,r,i,relaxed);
    std::set<Word> tails;
    board.resize(12);
    Counts counts(12);
    Radii worst{};
    enumerate(board,7,0,9,relaxed,earliest,counts,[&](const Word& w) {
        tails.emplace(w.begin()+7,w.end());
        Radii nearest; nearest.fill(100);
        for (int j=0; j<12; ++j) for (int r=0; r<4; ++r) {
            int i=w[j][r];
            if (i) nearest[i]=std::min(nearest[i],12-j+row_distance(0,r));
        }
        for (int i=1; i<=9; ++i) worst[i]=std::max(worst[i],nearest[i]);
    });
    if (Counts(counts.begin()+7,counts.end())!=Counts{25,84,62,16,10}
        || worst!=Radii{0,1,2,2,4,2,6,4,8,6}) throw std::logic_error("motif extension table");
    std::cout << "Weakened motif, five-column tails:\n";
    for (const auto& w:tails) { print_word(w); std::cout << '\n'; }
    board.resize(13);
    Counts full(13);
    enumerate(board,7,0,9,relaxed,earliest,full,[](const Word&){});
    std::cout << "Extension counts:";
    for (int h=7; h<13; ++h) std::cout << ' ' << full[h];
    std::cout << "\nDistance bounds at (0,12):";
    for (int i=1; i<=9; ++i) std::cout << ' ' << worst[i];
    std::cout << '\n';
    if (full[12]) throw std::logic_error("sixth successor exists");
}

void check_sharpness() {
    const std::vector<std::string> digits{
        "2131","1518","3121","1714","2131","1915",
        "3121","1416","2131","1517","3121","1814","2131","1615",
        "3121","1419","2131","1517","3121"};
    Radii distances; distances.fill(100);
    for (int j=0; j<19; ++j) for (int r=0; r<4; ++r) {
        int i=digits[j][r]-'0';
        if (j>=6 && j<14 && i==9) throw std::logic_error("nine in central eight");
        for (int t=0; t<=j; ++t) for (int s=0; s<4; ++s) {
            if ((t==j && s>=r) || digits[t][s]!=digits[j][r]) continue;
            int d=j-t+row_distance(r,s);
            distances[i]=std::min(distances[i],d);
            if (d<=i) throw std::logic_error("invalid sharpness witness");
        }
    }
    if (distances!=Radii{100,2,4,4,6,6,8,8,12,12}) throw std::logic_error("witness distances");
    std::cout << "19-column witness: valid, margins 6 and 5, center contains no nine.\n";
}

int main() {
    check_cores();
    check_extensions();
    check_sharpness();
}
