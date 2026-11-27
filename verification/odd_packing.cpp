// Exact local ten-color test on C4 times an open interval.
// Each input word lists the color-1 row masks, one hexadecimal digit per column.
// Colors 2 through 10 must cover the other vertices. No floating point arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using Bits = std::uint64_t;
using ColorSet = unsigned;
int population(Bits mask) { return __builtin_popcountll(mask); }
int first_index(Bits nonempty) { return __builtin_ctzll(nonempty); }
Bits bit(int index) { return Bits(1) << index; }

class LocalCover {
    std::vector<std::pair<int,int>> sites;
    std::array<std::vector<Bits>, 11> packings;
    std::array<std::array<Bits, 60>, 11> compatible{};
    std::array<std::unordered_set<Bits>, 512> impossible;
    Bits all_sites;

    // Bron--Kerbosch with a pivot lists every inclusion-maximal packing.
    void maximal(int color, Bits chosen, Bits candidates, Bits excluded) {
        if (!candidates) {
            if (!excluded) packings[color].push_back(chosen);
            return;
        }
        int pivot = -1, best = -1;
        for (Bits u = candidates | excluded; u; u &= u-1) {
            int v = first_index(u);
            int degree = population(compatible[color][v] & candidates);
            if (degree > best) { best = degree; pivot = v; }
        }
        Bits choices = candidates & ~compatible[color][pivot];
        for (; choices; choices &= choices-1) {
            int v = first_index(choices);
            Bits neighbors = compatible[color][v];
            maximal(color, chosen | bit(v), candidates & neighbors, excluded & neighbors);
            candidates &= ~bit(v);
            excluded |= bit(v);
        }
    }

    bool cover(Bits free, ColorSet colors, int singletons) {
        int vacancies = population(free);
        if (vacancies <= population(colors) + singletons) return true;
        std::array<int,11> capacity{};
        int total = singletons;
        for (ColorSet left = colors; left; left &= left-1) {
            int c = first_index(left);
            for (Bits p : packings[c])
                capacity[c] = std::max(capacity[c], population(p & free));
            total += capacity[c];
            if (capacity[c] == 1) {
                colors &= ~ColorSet(bit(c));
                ++singletons;
            }
        }
        int slack = total - vacancies;
        if (slack < 0) return false;
        if (!colors) return vacancies <= singletons;
        // The nine color bits occupy positions 2 through 10.
        auto &cache = impossible[colors >> 2];
        Bits key = (free << 4) | Bits(singletons);
        if (cache.count(key)) return false;

        std::vector<Bits> selected_options;
        int selected_color = -1;
        for (ColorSet left = colors; left; left &= left-1) {
            int c = first_index(left);
            int minimum = std::max(2, capacity[c] - slack);
            std::vector<Bits> options;
            for (Bits p : packings[c]) {
                Bits available = p & free;
                if (population(available) >= minimum) options.push_back(available);
            }
            std::sort(options.begin(), options.end());
            options.erase(std::unique(options.begin(), options.end()), options.end());
            if (selected_color < 0 || options.size() < selected_options.size()) {
                selected_color = c;
                selected_options = std::move(options);
            }
        }

        std::sort(selected_options.begin(), selected_options.end(),
                  [](Bits x, Bits y) { return population(x) > population(y); });
        ColorSet others = colors & ~ColorSet(bit(selected_color));
        // A legal class can be enlarged inside the free set without hurting
        // other classes. It suffices to test intersections with maximal packings.
        for (Bits chosen : selected_options)
            if (cover(free ^ chosen, others, singletons)) return true;
        // If this color is used at most once, its eventual vertex can be
        // selected after all remaining nonsingleton classes.
        if (capacity[selected_color] - slack <= 1 &&
            cover(free, others, singletons+1)) return true;
        if (cache.size() < 250000) cache.insert(key);
        return false;
    }

public:
    explicit LocalCover(const std::string &word) {
        for (int j=0; j<int(word.size()); ++j) {
            if (std::string("012458a").find(word[j]) == std::string::npos)
                throw std::invalid_argument("Invalid first-color mask");
            int mask = word[j] == 'a' ? 10 : word[j]-'0';
            for (int r=0; r<4; ++r)
                if (!(mask & (1 << r))) sites.emplace_back(j,r);
        }
        if (sites.size() > 59) throw std::invalid_argument("Local window too wide");
        all_sites = bit(int(sites.size()))-1;
        for (int c=2; c<=10; ++c) {
            for (int v=0; v<int(sites.size()); ++v) {
                auto [j,r] = sites[v];
                for (int w=0; w<int(sites.size()); ++w) {
                    auto [k,s] = sites[w];
                    int dr = std::abs(r-s);
                    if (std::abs(j-k)+std::min(dr,4-dr)>c) compatible[c][v] |= bit(w);
                }
            }
            maximal(c,0,all_sites,0);
        }
    }
    bool feasible() { return cover(all_sites, (1u<<11)-4, 0); }
};

int main() {
    for (std::string word; std::cin >> word; )
        std::cout << (LocalCover(word).feasible() ? "YES" : "NO") << std::endl;
}
