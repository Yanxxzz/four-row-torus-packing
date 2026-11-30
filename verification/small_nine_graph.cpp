#include <array>
#include <cstdint>
#include <iostream>
#include <queue>
#include <vector>

// Count assignments into the labeled palette 1,...,9 with both axes labeled.
// Distances are obtained from the graph edges, including the two cyclic seams.
class TorusCount {
public:
    explicit TorusCount(int width) : q(width), vertices(4 * width), forbidden(vertices) {
        for (int start = 0; start < vertices; ++start) {
            std::vector<int> distance(vertices, -1);
            std::queue<int> pending;
            pending.push(start);
            distance[start] = 0;
            while (!pending.empty()) {
                const int vertex = pending.front();
                pending.pop();
                const int column = vertex / 4;
                const int row = vertex % 4;
                const std::array<int, 4> adjacent{
                    4 * ((column + 1) % q) + row, 4 * ((column + q - 1) % q) + row,
                    4 * column + (row + 1) % 4, 4 * column + (row + 3) % 4};
                for (const int next : adjacent) {
                    if (distance[next] >= 0) continue;
                    distance[next] = distance[vertex] + 1;
                    pending.push(next);
                }
            }
            for (int vertex = 0; vertex < start; ++vertex) {
                for (int label = distance[vertex]; label <= 9; ++label) {
                    forbidden[start][label] |= std::uint64_t{1} << vertex;
                }
            }
        }
    }

    std::uint64_t count(int vertex = 0) {
        if (vertex == vertices) return 1;
        const auto bit = std::uint64_t{1} << vertex;
        std::uint64_t total = 0;
        for (int label = 1; label <= 9; ++label) {
            if (occupied[label] & forbidden[vertex][label]) continue;
            occupied[label] |= bit;
            total += count(vertex + 1);
            occupied[label] ^= bit;
        }
        return total;
    }

private:
    int q, vertices;
    std::vector<std::array<std::uint64_t, 10>> forbidden;
    std::array<std::uint64_t, 10> occupied{};
};

int main() {
    for (int width = 3; width <= 9; ++width) {
        std::cout << width << " " << TorusCount(width).count() << std::endl;
    }
}
