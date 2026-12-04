const eq=(a,b)=>{if(a!==b) throw Error(String(a)+" != "+String(b));}; let tests=0;
const z=n=>Array.from({length:n},()=>Array(n).fill(0n));
function pf(M){let n=M.length;if(!n)return 1n;let s=0n;for(let j=1;j<n;j++)if(M[0][j]){let ids=Array.from({length:n-1},(_,k)=>k+1).filter(k=>k!==j);s+=(j%2?1n:-1n)*M[0][j]*pf(ids.map(k=>ids.map(l=>M[k][l])))}return s;}
let seed=17;const rnd=()=>{seed=(1103515245*seed+12345)%2147483647;return BigInt(seed%11-5);};
function pair(f,g){let s=0n;for(let k=0;k<f.length;k+=2)s+=f[k+1]*g[k];return s}
function vacuumWord(row,init=0) {let v=Array(8).fill(0n);v[init]=1n;for(let j=row.length-1;j>=0;j--){let w=Array(8).fill(0n);for(let m=0;m<8;m++)for(let k=0;k<3;k++){let b=1<<k,e=(m&(b-1)).toString(2).replace(/0/g,"").length%2?-1n:1n;w[m^b]+=e*v[m]*row[j][2*k+((m&b)?0:1)];}v=w;}return v[init]}
for(let it=0;it<80;it++){
let rows=Array.from({length:6},()=>Array.from({length:6},rnd)), V=z(6);for (let i=0;i<6;i++)for(let j=i+1;j<6;j++){// ordinary vacuum annihilation then creation
V[i][j]=rows[i].reduce((a,x,k)=>a+(k%2===0?x*rows[j][k+1]:0n),0n);V[j][i]=-V[i][j];
}eq(vacuumWord(rows),pf(V));tests++;
const occ=[1n,2n,1n],G=z(6);let total=0n;
for(let m=0;m<8;m++){let w=1n;for(let k=0;k<3;k++)w*=(m&(1<<k))?occ[k]:3n-occ[k];total+=w*vacuumWord(rows,m);}
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){let c=pair(rows[i],rows[j]);let g=0n;for(let k=0;k<3;k++)g+=(3n-occ[k])*(rows[i][2*k]*rows[j][2*k+1]-rows[i][2*k+1]*rows[j][2*k]);G[i][j]=3n*c+g;G[j][i]=-G[i][j];}
eq(total,pf(G));tests++;
let M=z(4),I=z(4),B=Array.from({length:4},()=>Array.from({length:6},rnd)),Y=Array.from({length:4},()=>Array.from({length:6},rnd));for(let k=0;k<4;k+=2){const a=(it&1)?1n:-1n;M[k][k+1]=a;M[k+1][k]=-a;I[k][k+1]=-a;I[k+1][k]=a;}
let C=z(6),K=z(6),H=z(10),RR=Array.from({length:4},()=>Array(6).fill(0n));for(let a=0;a<4;a++){for(let b=0;b<4;b++)H[a][b]=M[a][b];for(let i=0;i<6;i++){H[a][i+4]=B[a][i];H[i+4][a]=-B[a][i];RR[a][i]=B[a][i]-Y.reduce((s,r,b)=>s+M[a][b]*r[i],0n);}}
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){C[i][j]=pair(rows[i],rows[j]);C[j][i]=-C[i][j];H[i+4][j+4]=C[i][j];H[j+4][i+4]=-C[i][j];let t=0n,est=0n,rem=0n; for(let a=0;a<4;a++){est+=B[a][i]*Y[a][j]-Y[a][i]*B[a][j];for(let b=0;b<4;b++){t+=B[a][i]*I[a][b]*B[b][j];est+=Y[a][i]*M[a][b]*Y[b][j];rem+=RR[a][i]*I[a][b]*RR[b][j];}}eq(t,est+rem);tests++;K[i][j]=C[i][j]+t;K[j][i]=-K[i][j];}
eq(pf(H),pf(M)*pf(K));tests++;
}
const S=z(8);for(let k=0;k<8;k+=2){S[k][k+1]=1n;S[k+1][k]=-1n;}eq(pf(S),1n);tests++;S[0][1]=0n;S[1][0]=0n;eq(pf(S),0n);tests++;
const H=[[0n,0n,1n,0n],[0n,0n,0n,1n],[-1n,0n,0n,0n],[0n,-1n,0n,0n]];eq(pf(H),-1n);tests++; // nonzero bordered mark at singular vacuum
console.log(tests+" exact checks");
