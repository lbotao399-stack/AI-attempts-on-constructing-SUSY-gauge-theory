// Scalar rational replay of the Schur algebra, not a synthetic gauge field.
let count=0;
function check(b){if(!b)throw Error("identity "+count);count++;}
for(let i=1n;i<=7n;i++)for(let j=1n;j<=7n;j++)
for(let P of [0n,1n])for(let Q of [0n,1n])
for(let t=1n;t<=7n;t++)for(let l=0n;l<=2n;l++)for(let s of [-1n,0n,1n]){
// Inputs: t/8, u+=i/8, u-=j/8, tau=1/4, s/16, L=l/8.
// Upper/lower diagonal, offdiagonal all scaled by 64.
const B=128n-16n*t+16n*(1n+Q)+4n*s+t*j, X=t*i-16n*(1n-P)-4n*s;
const Y=t*l;
check(B>0n);
const negSs=B*B+Y*Y;
const dsMinus=(i-1n)*B*B+2n*t*l*l*B+(15n-j)*Y*Y;
check(negSs>0n && dsMinus>=0n);
// Step t/8 -> (t+1)/8 and s/16 -> s/16+1/128,
// i.e. ray slope 1/16, at half the test lower U bound 1/8.
// Use all block coefficients now scaled by 128.
const B1=2n*(B-16n+j)+1n, X1=2n*(X+i)-1n, Y1=2n*(t+1n)*l;
check(B1>0n && (X1*B1+Y1*Y1)*(2n*B)>(4n*(X*B+Y*Y))*B1);
}
if(count!==37044)throw Error("unexpected coverage "+count);
