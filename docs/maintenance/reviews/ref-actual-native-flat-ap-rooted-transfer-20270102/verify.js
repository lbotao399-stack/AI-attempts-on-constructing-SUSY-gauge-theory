let n=0;function eq(a,b){if(a!==b)throw Error(a+' != '+b);n++}
function mod(a,N){return ((a%N)+N)%N}
function lift(a,N){let t=mod(a,N);return t>Math.floor((N-1)/2)?t-N:t;}
function par(a){return mod(a,2)?-1:1;}
function wind(x,z,N){return par(Math.floor((x+z)/N));}
for(let N of [3,4,5,8,9,12])for(let L of [3,5,7]){
let F=N*L,mid=(L-1)/2;
for(let a=0;a<F;a++)for(let x=0;x<F;x++)for(let b=0;b<N;b++){
let ax=Math.floor(x/L),r=mod(x,L)-mid;
let sx=lift(x-a,F),wx=(a+sx-x)/F,u=(a+sx-mid-r)/L-b;
eq(u,ax-b+N*wx);eq(wind(b,u,N),wind(a,sx,F));
for(let z of [-2*N-1,-N,-Math.floor(N/2),-1,0,1,Math.floor(N/2),N,2*N+1]){
let y=mod(ax+z,N),vy=lift(y-b,N);
eq(wind(b,u+z,N),wind(b,u,N)*wind(ax,z,N));
let d=(u+z-vy)/N;if(!Number.isInteger(d))throw Error('noninteger');eq(wind(a,sx,F)*wind(ax,z,N)*wind(b,vy,N),par(d));
if(u+z===vy)eq(par(d),1);
}
}
}
console.log(n+' exact sign/residue identity checks passed')