// Exact Gaussian-integer divided-power polynomial spin jets.
const I=[0,1], Z=[0,0], O=[1,0], N=[-1,0];
function mul(a,b){return[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]]}
const p1=[[Z,O],[O,Z]],p2=[[Z,[0,-1]],[I,Z]],p3=[[O,Z],[Z,N]],eye=[[O,Z],[Z,O]];
const G=[p1,p2,p3,eye].map((s,k)=>Array.from({length:4},(_,a)=>Array.from({length:4},(_,b)=>{
if((a<2)===(b<2))return Z;return k===3?s[a%2][b%2]:mul(a<2?I:[0,-1],s[a%2][b%2])})));
function add(P,s,d,v){if(!v[0]&&!v[1])return;let k=[s,...d].join(","),w=P.get(k)||Z;let u=[w[0]+v[0],w[1]+v[1]];if(!u.every(Number.isSafeInteger))throw Error("unsafe integer");if(u[0]||u[1])P.set(k,u);else P.delete(k)}
function lin(P,Q,sg=1){let R=new Map(P);for(let[k,v]of Q){let [s,...d]=k.split(",").map(Number);add(R,s,d,mul([sg,0],v))}return R}
function der(P,i){let R=new Map();for(let[k,v]of P){let [s,...d]=k.split(",").map(Number);if(d[i]){d[i]--;add(R,s,d,v)}}return R}
function gamma(P,i){let R=new Map();for(let[k,v]of P){let [s,...d]=k.split(",").map(Number);for(let j=0;j<4;j++)add(R,j,d,mul(G[i][j][s],v))}return R}
function D(P){let R=new Map();for(let i=0;i<4;i++)R=lin(R,gamma(der(P,i),i));return R}
// A=gamma4 gamma_j d_j
function A(P){let R=new Map();for(let i=0;i<3;i++)R=lin(R,gamma(gamma(der(P,i),i),3));return R}
function J(P){let R=new Map(),Q=gamma(P,3),r=0;while(Q.size){for(let[k,v]of Q){let[s,...d]=k.split(",").map(Number);d[3]+=r+1;add(R,s,d,mul([r%2?-1:1,0],v))}Q=A(Q);r++;if(r>40)throw Error("bad A")}return R}
// A generic odd higher derivative Taylor stand-in (not physical stationary coefficients).
function K(P){return lin(gamma(der(der(der(P,0),0),0),0),gamma(der(der(der(P,1),1),2),2))}
function L(P){return lin(D(P),K(P))}
function B(P){let R=new Map(),Q=new Map(P),r=0;while(Q.size){R=lin(R,J(Q),r%2?-1:1);Q=K(J(Q));r++;if(r>40)throw Error("bad KJ")}return R}
function eq(P,Q){return !lin(P,Q,-1).size}
function* exps(n){for(let a=0;a<=n;a++)for(let b=0;b<=n-a;b++)for(let c=0;c<=n-a-b;c++)yield[a,b,c,n-a-b-c]}
let checks=0,nontrivial=0;for(let n=0;n<=6;n++)for(let a of exps(n))for(let s=0;s<4;s++){let P=new Map();add(P,s,a,O);if(!eq(D(J(P)),P)||!eq(L(B(P)),P))throw Error("right inverse");let phi=lin(P,J(D(P)),-1);if(D(phi).size)throw Error("free solution");let psi=lin(phi,B(L(phi)),-1);if(L(psi).size)throw Error("flat solution");if(!eq(psi,phi))nontrivial++;
// Toy first background operator with polynomial degree increase by 1: multiply x1 (divided-power convention), gamma2
let Q=new Map();for(let[k,v]of gamma(psi,1)){let[c,...d]=k.split(",").map(Number);d[0]++;add(Q,c,d,mul([d[0],0],v))}let corr=B(Q);if(!eq(L(corr),Q))throw Error("first background");checks++}
if(!nontrivial)throw Error("no corrections tested");
console.log("PASS "+checks+" polynomial spinor basis fixtures, "+nontrivial+" nontrivial flat corrections; exact first-background cancellation");
