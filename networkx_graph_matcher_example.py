# https://networkx.org/documentation/stable/reference/classes/graph.html
import networkx as nx

# This example graphs are from Fig. 1 of the following paper.
# 
# V. Carletti, P. Foggia, A. Saggese, M. Vento,
# "Introducing VF3: A New Algorithm for Subgraph Isomorphism",
# GbRPR 2017, LNCS 10310, pp. 128-139.

# pattern graph
G1 = nx.Graph()
G1.add_node(1, label="A")
G1.add_node(2, label="B")
G1.add_node(3, label="C")
G1.add_node(4, label="B")
G1.add_node(5, label="D")
G1.add_edges_from([(1, 2), (1, 3), (1, 5), (2, 3), (3, 4), (3, 5), (4, 5)])

# target graph
G2 = nx.Graph()
G2.add_node(1, label="D")
G2.add_node(2, label="B")
G2.add_node(3, label="C")
G2.add_node(4, label="B")
G2.add_node(5, label="D")
G2.add_node(6, label="A")
G2.add_edges_from(
    [(1, 2), (1, 3), (1, 6), (2, 3), (3, 4), (3, 6), (4, 5), (4, 6), (5, 6)]
)

# Note that in networkx's GraphMatcher, the target is the first argument and the pattern is the second.
# The resulting matches are also mappings from the target nodes to the pattern nodes.
isomatcher = nx.isomorphism.GraphMatcher(
    G2, G1, node_match=lambda d2, d1: d2["label"] == d1["label"]
)
print(list(isomatcher.subgraph_isomorphisms_iter()))
# => [{6: 1, 4: 2, 3: 3, 2: 4, 1: 5}]
