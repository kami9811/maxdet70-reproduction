from flint import fmpz_mat, fmpz_poly
A = {1,2,3,4,7,9,11,15,16,17,20,23,25,26,31,32,33}
B = {1,3,5,7,15,16,17,18,20,21,23,24,27,28,30,31,32}
x = fmpz_poly([0,1])
p4 = (x-34)**66 * (x-68)**2 * (x*x-70*x+1156)
p6 = (x-34)**64 * (x-68)**2 * (x*x-69*x+1156)**2
def entry(S,i,j):
    return -1 if (j-i)%34+1 in S else 1
for m in range(16):
    K = [1 if m >> k & 1 else -1 for k in range(4)]
    rows = [K[:2]+[1]*68, K[2:]+[1]*34+[-1]*34]
    for i in range(34):
        rows.append([1,1]+[entry(A,i,j) for j in range(34)]
                         +[entry(B,i,j) for j in range(34)])
    for i in range(34):
        rows.append([1,-1]+[entry(B,j,i) for j in range(34)]
                          +[-entry(A,j,i) for j in range(34)])
    X = fmpz_mat(rows)
    assert abs(X.det()) == 2 * 68**35
    poly = ((X*X.transpose())/2).charpoly()
    assert poly == (p4 if K[0]*K[1]*K[2]*K[3] == 1 else p6)
