// Build one private shared library. The census generator is never called.
#include "structure.cpp"

// The extra graph on T has already been ORed into g. A zero second triple
// means that the other side has been spent adding edges on T. No spare hub.
extern "C" int find_model(Mask g, Mask d, Mask a, Mask e, Mask b, Mask *out) {
    int k = 0;
    for (int j = 1; j < 7; ++j)
        for (int i = 0; i < j; ++i) indexOf[i][j] = indexOf[j][i] = k++;
    Adj graph = decode(g);
    attach(graph, {d, a}, 7);
    if (e) attach(graph, {e, b}, 9);
    std::array<Mask, 7> bags{};
    if (!minor(graph, e ? 11 : 9, &bags)) return 0;
    std::copy(bags.begin(), bags.end(), out);
    return 1;
}
