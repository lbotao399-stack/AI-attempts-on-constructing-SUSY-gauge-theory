const gcd=(a,b)=>b?gcd(b,a%b):a>0n?a:-a;
const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const d=gcd(a,b);return [a/d,b/d];};
const add=(x,y)=>Q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]);
const neg=x=>Q(-x[0],x[1]), sub=(x,y)=>add(x,neg(y));
const mul=(x,y)=>Q(x[0]*y[0],x[1]*y[1]);
const div=(x,y)=>Q(x[0]*y[1],x[1]*y[0]);
const lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
const chk=(x,y,n)=>{if(!lt(x,y))throw Error(n)};
const power=(x,k)=>k?mul(x,power(x,k-1)):Q(1);
const a=Q(1,1024), L=Q(3), sigma=Q(1,1n<<24n);
const ep=t=>div(Q(1),sub(Q(1),t));
const exp_quadratic=t=>add(add(Q(1),t),div(power(t,2),mul(Q(2),sub(Q(1),t))));
const pi=Q(22,7), bad=Q(1,256), x=add(Q(1,8),mul(Q(4),sigma));
chk(div(Q(18),power(Q(5,2),2)),Q(3),"Taylor remainder");
chk(ep(mul(Q(4),sigma)),Q(17,16),"filter");
chk(div(add(Q(1),mul(Q(2),bad)),sub(Q(1),mul(Q(2),power(bad,2)))),Q(17,16),"Clifford");
chk(add(pi,mul(Q(2),power(Q(17,16),2))),Q(6),"reference covariance");
chk(mul(Q(48),mul(pi,a)),Q(1,4),"fine perturbation");
chk(div(mul(Q(612),a),L),Q(1,3),"far inverse");
chk(mul(mul(Q(9,2),Q(3)),Q(204)),Q(2800),"far difference");
chk(sub(exp_quadratic(x),Q(1)),Q(1,7),"principal filter");
const B0=sub(add(Q(1,2),Q(17,16)),Q(6,7));
chk(B0,Q(3,4),"nonprincipal reference");
chk(add(B0,div(mul(Q(204),a),L)),Q(1),"nonprincipal output");
const P0=mul(Q(3),add(Q(1,16),add(Q(1,1n<<16n),Q(1,1n<<23n))));
chk(P0,Q(1,5),"principal reference");
chk(add(P0,div(mul(Q(3,256),a),L)),Q(1,4),"principal output");
chk(add(Q(1,7),Q(1,4)),Q(1,2),"local inverse");
chk(add(Q(9,256),Q(204,4)),Q(52),"local difference");

const filter=(L)=>{
 const h=(L-1)/2, out=new Map();
 // Sum aliases annihilates all powers except multiples of L.
 for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++){
  if((x+y)%L===0)out.set(x+y,(out.get(x+y)??0)+1);
 }
 if(out.size!==1 || out.get(0)!==L)throw Error("Parseval");
};
[3,9,27,81].forEach(filter);
const det=A=>A.length===0?Q(1):A[0].reduce((v,a,j)=>add(v,mul(mul(Q((-1)**j),a),det(A.slice(1).map(row=>row.filter((_,i)=>i!==j))))),Q(0));
const ds=[Q(0),Q(2),Q(5)], us=[Q(2),Q(-1),Q(4)], vs=[Q(3),Q(7),Q(5)], l=Q(3), c=Q(1,3);
for(const principal of [Q(0),Q(-1,4),Q(1,11),Q(3)]) {
 ds[0]=principal;
 const M=ds.map((x,i)=>ds.map((_,j)=>add(i===j?x:Q(0),div(mul(us[i],vs[j]),mul(l,c)))));
 const B=[1,2].reduce((v,i)=>add(v,div(mul(us[i],vs[i]),mul(l,ds[i]))),c);
 const U=add(mul(us[0],vs[0]),mul(mul(l,ds[0]),B));
 const fact=div(mul(mul(ds[1],ds[2]),U),mul(l,c));
 const direct=det(M);
 if(direct.toString()!==fact.toString())throw Error("principal determinant");
}

