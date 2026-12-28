// Exact quaternionic bare scalar cone and angular-bubble fixture; NodeJS portable.
const J=[[0n,1n],[-1n,0n]];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const neg=a=>[-a[0],-a[1]];
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const scale=(a,n)=>[a[0]*n,a[1]*n];
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const zero=[0n,0n];
const quat=q=>[[[q[0],q[1]],[q[2],q[3]]],[[-q[2],q[3]],[q[0],-q[1]]]];
let seed=35n;function rnd(){seed=(seed*48271n)%2147483647n;return seed%9n-4n;}
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
function pf4(M){return add(add(mul(M[0][1],M[2][3]),neg(mul(M[0][2],M[1][3]))),mul(M[0][3],M[1][2]));}
function run(){
 let q=Array.from({length:3},()=>Array.from({length:3},()=>Array.from({length:4},rnd)));
 let G=q.map(row=>row.map(quat));function cov(i,j){let a=i>>1,b=j>>1;if(i<6&&j>=6)return G[a][b-3][i%2][j%2];if(j<6&&i>=6)return neg(cov(j,i));return zero;}
 function bil(a,b,c,d){let acc=zero;for(let x=0;x<2;x++)for(let y=0;y<2;y++)for(let u=0;u<2;u++)for(let v=0;v<2;v++){let inds=[2*a+x,2*b+y,6+2*c+u,6+2*d+v];let mat=inds.map(i=>inds.map(j=>cov(i,j)));acc=add(acc,scale(pf4(mat),J[x][y]*J[u][v]));}return acc;}
 let A=zero,B=zero,tot=0n,cross=0n,tr=[0n,0n,0n,0n];for(let a=0;a<3;a++)for(let b=0;b<3;b++){A=add(A,bil(a,a,b,b));B=add(B,bil(a,b,b,a));tot+=dot(q[a][b],q[a][b]);cross+=dot(q[a][b],q[b][a]);if(a===b)tr=tr.map((x,i)=>x+q[a][a][i]);}
 // use integer norms scaled by factors 3 and 2 to avoid rational fields.
 let A0=-4n*tot,B0=-2n*(cross+dot(tr,tr));
 if(!eq(A,[A0,0n])||!eq(B,[B0,0n]))throw Error("Wick");
 if(!(2n*A0<=B0&&2n*B0>=4n*A0&&2n*B0<=-A0))throw Error("cone");
 return [A0.toString(),B0.toString()];
}
let h;for(let i=0;i<256;i++)h=run();
// Angular coefficient of transverse scalar bubble:
// 4*[1/2+4*(2/24-1/4)+2/4] = 4/3, integer denominator24.
const numerator=4n*(12n+4n*(2n-6n)+12n);
if(numerator!==32n)throw Error("angular");
console.log("PASS",256,"quaternionic Wick cone fixtures; angular",numerator.toString()+"/24",h);
